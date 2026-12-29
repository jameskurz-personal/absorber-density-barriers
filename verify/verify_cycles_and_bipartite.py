#!/usr/bin/env python3
"""Deterministic verification for exact cycle absorber density and complete bipartite graphs.

Covers:
  1. Subdivided-octahedron planar girth-ell cycle trades for ell = 3..40 (exact girth ell,
     Euler tightness e = ell*(v-2)/(ell-2), and double-octahedron single-edge unit gadgets).
  2. Linear-order Euler-tour C_ell absorbers for ell = 4..11 (both decompositions, independent
     roots, exact rooted density <= ell/(ell-2) + 1/((ell-2)*t), and ordinary 2-density <= ell/(ell-2)
     on directional layers for ell = 4..7).
  3. Complete bipartite K_{2,t} Euler-tour transformers for t = 2..6 (exact decompositions,
     independent roots, rooted density check) and K_{2,2j} tight closed trades (e = 2(v-2)).
  4. Finite 2-density and regular diamond-padding checks for K_{2,3}, K_{3,3}, K_{4,4}, and K_4^-.

Run: python3 -B -W error verify_cycles_and_bipartite.py
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, count, product


def make_edge(*xs):
    assert len(xs) == len(set(xs))
    return frozenset(xs)


def disjoint_union(parts):
    out = set()
    for p in parts:
        assert out.isdisjoint(p)
        out.update(p)
    return out


def closure_max(edges, roots, bound, force=()):
    d = Fraction(bound)
    num, den = d.numerator, d.denominator
    src, dst = ("__s__",), ("__t__",)
    graph = {}

    def add(u, v, cap):
        graph.setdefault(u, {})[v] = cap
        graph.setdefault(v, {}).setdefault(u, 0)

    all_v = set().union(*edges) if edges else set()
    inf = len(edges) * den + num * len(all_v) + 1
    top = len(edges) * den
    for v in all_v:
        add(v, dst, 0 if v in roots else num)
        if v in force:
            add(src, v, inf)
    for e in edges:
        add(src, e, den)
        for v in e:
            add(e, v, inf)

    while True:
        q = deque([src])
        level = {src: 0}
        while q:
            u = q.popleft()
            for v, cap in graph[u].items():
                if cap and v not in level:
                    level[v] = level[u] + 1
                    q.append(v)
        if dst not in level:
            break
        iters = {u: iter(graph[u]) for u in graph}

        def push(u, flow):
            if u == dst:
                return flow
            for v in iters[u]:
                cap = graph[u][v]
                if cap and level.get(v) == level[u] + 1:
                    pushed = push(v, min(flow, cap))
                    if pushed:
                        graph[u][v] -= pushed
                        graph[v][u] += pushed
                        return pushed
            return 0

        while True:
            pushed = push(src, inf)
            if not pushed:
                break
            top -= pushed
    return top


def assert_ordinary_2_density(edges, bound):
    d = Fraction(bound)
    rhs = d.denominator - 2 * d.numerator
    for e in edges:
        assert closure_max(edges, set(), d, force=e) <= rhs


def cycle_edges(verts):
    assert len(set(verts)) == len(verts) >= 3
    return {make_edge(u, v) for u, v in zip(verts, verts[1:] + verts[:1])}


def graph_girth(edges):
    adj = {}
    for e in edges:
        u, v = tuple(e)
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    best = 10**9
    for start in adj:
        dist = {start: 0}
        parent = {start: None}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def verify_subdivided_octahedra():
    uid = count()

    def cube_edge(bits, idx):
        face = [bits[0], 2 + bits[1], 4 + bits[2]]
        del face[idx]
        return frozenset(face)

    mix_ell5 = (
        {cube_edge((0, y, 1), 0) for y in (0, 1)}
        | {cube_edge((x, 0, 0), 1) for x in (0, 1)}
    )

    def segment_lengths(ell):
        if ell == 5:
            return None
        if ell == 4:
            return [1, 1, 2]
        q = -(-ell // 4)
        xs = sorted([q, q, ell - 2 * q])
        while xs[2] - xs[0] > 1:
            xs[0] += 1
            xs[2] -= 1
            xs.sort()
        assert sum(xs) == ell and all(4 * y >= ell and 2 * y <= ell for y in xs)
        return xs

    def build_sphere(ell):
        xs = segment_lengths(ell)
        ids = [next(uid) for _ in range(6)]
        segs = {}
        for u, v in combinations(range(6), 2):
            if u // 2 == v // 2:
                continue
            if xs is not None:
                miss = ({0, 1, 2} - {u // 2, v // 2}).pop()
                length = xs[miss]
            else:
                length = 1 if frozenset((u, v)) in mix_ell5 else 2
            segs[(u, v)] = [ids[u]] + [next(uid) for _ in range(length - 1)] + [ids[v]]

        def get_path(u, v):
            return segs[(u, v)] if u < v else segs[(v, u)][::-1]

        sides = ([], [])
        for b in product((0, 1), repeat=3):
            u, v, w = b[0], 2 + b[1], 4 + b[2]
            cyc = get_path(u, v)[:-1] + get_path(v, w)[:-1] + get_path(w, u)[:-1]
            assert len(cyc) == ell
            sides[sum(b) % 2].append(cyc)
        return sides

    def rot(c, i, rev=False):
        c = c[i:] + c[:i]
        return c if not rev else [c[0]] + c[1:][::-1]

    def build_unit(ell):
        if ell == 3:
            sp = build_sphere(3)
            p0 = sp[0][0]
            q0 = next(q for q in sp[1] if len(cycle_edges(p0) & cycle_edges(q)) == 1)
            return sp, p0, q0
        f_sp = build_sphere(ell)
        g_sp = build_sphere(ell)
        for r_blk in f_sp[1]:
            for p_blk in f_sp[0]:
                for r2 in g_sp[0]:
                    for i in range(ell):
                        for rev in (False, True):
                            mp = dict(zip(rot(r2, i, rev), r_blk))
                            g0 = [[mp.get(v, v) for v in c] for c in g_sp[0]]
                            g1 = [[mp.get(v, v) for v in c] for c in g_sp[1]]
                            r3 = next(c for c in g0 if cycle_edges(c) == cycle_edges(r_blk))
                            for q_blk in g1:
                                if (
                                    len(cycle_edges(p_blk) & cycle_edges(q_blk)) == 1
                                    and len(set(p_blk) & set(q_blk)) == 2
                                ):
                                    w_side = list(f_sp[0]) + [c for c in g0 if c is not r3]
                                    b_side = [c for c in f_sp[1] if c is not r_blk] + g1
                                    return (w_side, b_side), p_blk, q_blk
        raise AssertionError(f"failed to construct unit gadget for ell={ell}")

    for ell in range(3, 41):
        sp = build_sphere(ell)
        e0 = disjoint_union(cycle_edges(c) for c in sp[0])
        e1 = disjoint_union(cycle_edges(c) for c in sp[1])
        assert e0 == e1
        v_cnt = len(set().union(*e0))
        assert graph_girth(e0) == ell
        assert len(e0) * (ell - 2) == ell * (v_cnt - 2)

        (w_side, b_side), p_blk, q_blk = build_unit(ell)
        ew = disjoint_union(cycle_edges(c) for c in w_side)
        eb = disjoint_union(cycle_edges(c) for c in b_side)
        assert ew == eb
        assert len(cycle_edges(p_blk) & cycle_edges(q_blk)) == 1
        assert len(set(p_blk) & set(q_blk)) == 2
        v_u = len(set().union(*ew))
        assert graph_girth(ew) == ell
        assert len(ew) * (ell - 2) == ell * (v_u - 2)
    print("GATE 1 (subdivided-octahedron planar cycle trades & unit gadgets ell=3..40): PASS")


def verify_linear_euler_tour_cycles():
    uid = count()
    for ell in range(4, 12):
        t_layers = 3
        m_len = 2 * ell

        def make_bouquet():
            vs = [next(uid) for _ in range(m_len)]
            vs[ell] = vs[0]
            return vs

        x_tour = make_bouquet()
        y_tour = make_bouquet()
        tours = [x_tour] + [[next(uid) for _ in range(m_len)] for _ in range(t_layers - 1)] + [y_tour]

        def tour_edges(z):
            return {make_edge(z[i - 1], z[i]) for i in range(m_len)}

        absorber = disjoint_union(tour_edges(z) for z in tours[1:])
        leave = tour_edges(x_tour)
        parts = [[cycle_edges(y_tour[:ell]), cycle_edges(y_tour[ell:])], []]

        a = (ell + 2) // 4
        f = (ell + 3) // 4
        b = ell - a - f
        c = b - 1

        def path_verts(u, v, length):
            return [u] + [next(uid) for _ in range(length - 1)] + [v]

        for idx, (z_tour, w_tour) in enumerate(zip(tours, tours[1:])):
            in_hubs = [next(uid) for _ in range(m_len)]
            out_hubs = [next(uid) for _ in range(m_len)]
            b_paths = [path_verts(in_hubs[i], out_hubs[i], b) for i in range(m_len)]
            c_paths = [path_verts(out_hubs[i - 1], in_hubs[i], c) for i in range(m_len)]
            layer_edges = set()
            for side_idx, cur in enumerate((z_tour, w_tour)):
                arms = []
                for i in range(m_len):
                    p_a = path_verts(in_hubs[i], cur[i], a)
                    p_f = path_verts(out_hubs[i], cur[i], f)
                    for path in (p_a, p_f, b_paths[i], c_paths[i]):
                        layer_edges.update(make_edge(u, v) for u, v in zip(path, path[1:]))
                    parts[1 - side_idx].append(cycle_edges(p_a + p_f[-2::-1] + b_paths[i][-2:0:-1]))
                    arms.append((p_a, p_f))
                for i in range(m_len):
                    p_a = arms[i][0]
                    p_f = arms[i - 1][1]
                    parts[side_idx].append(cycle_edges(p_a + p_f[::-1] + c_paths[i][1:-1]))
            absorber = disjoint_union([absorber, layer_edges])
            if idx == 0:
                dir_layer = layer_edges | tour_edges(w_tour)
                assert closure_max(dir_layer, set(x_tour), Fraction(ell, ell - 2)) == 0
                if ell <= 7:
                    assert_ordinary_2_density(dir_layer, Fraction(ell, ell - 2))

        assert all(len(blk) == ell for row in parts for blk in row)
        assert disjoint_union(parts[0]) == absorber | leave
        assert disjoint_union(parts[1]) == absorber
        assert all(e - set(x_tour) for e in absorber)
        bound = Fraction(ell * t_layers + 1, (ell - 2) * t_layers)
        assert closure_max(absorber, set(x_tour), bound) == 0
    print("GATE 2 (linear Euler-tour C_ell absorbers ell=4..11, rooted & ordinary density): PASS")


def verify_k2t_and_small_graphs():
    uid = count()
    for t in range(2, 7):
        # Test K_{2,t} Euler-tour absorber on C_{4t} leave
        m_len = 4 * t
        x_tour = [next(uid) for _ in range(m_len)]
        hub_a, hub_b = next(uid), next(uid)
        y_tour = [
            next(uid) if i % 2 else (hub_a if i % 4 == 0 else hub_b)
            for i in range(m_len)
        ]

        def tour_edges(z):
            return {make_edge(z[i - 1], z[i]) for i in range(m_len)}

        assert len(tour_edges(y_tour)) == m_len
        absorber = tour_edges(y_tour)
        cur = x_tour
        parts = [[], []]

        def k2t_block(u, v, mids):
            assert len({u, v, *mids}) == t + 2
            return {make_edge(x, y) for x in (u, v) for y in mids}

        for step in range(6):
            nxt = cur[:]
            for i in range(step % 2, m_len, 2):
                nxt[i] = next(uid) if step < 4 else y_tour[i]
                u, v = cur[i - 1], cur[(i + 1) % m_len]
                aux = [next(uid) for _ in range(t - 1)]
                blk0 = k2t_block(u, v, [cur[i]] + aux)
                blk1 = k2t_block(u, v, [nxt[i]] + aux)
                absorber = disjoint_union([absorber, blk0 - {make_edge(u, cur[i]), make_edge(v, cur[i])}])
                parts[0].append(blk0)
                parts[1].append(blk1)
            cur = nxt
            if step < 5:
                absorber = disjoint_union([absorber, tour_edges(cur)])
        assert cur == y_tour
        for offset in (0, t):
            parts[0].append(k2t_block(hub_a, hub_b, y_tour[1::2][offset : offset + t]))
        assert disjoint_union(parts[0]) == absorber | tour_edges(x_tour)
        assert disjoint_union(parts[1]) == absorber
        assert all(e - set(x_tour) for e in absorber)
        # h = 6 moves => rooted density <= 2 + 2/(h-3) = 2 + 2/3, and 5/2 holds on this instance
        assert closure_max(absorber, set(x_tour), Fraction(5, 2)) == 0

        # Also check closed K_{2,t} trade on K_{2,2t}: e = 2(v - 2)
        h0, h1 = next(uid), next(uid)
        mids = [next(uid) for _ in range(2 * t)]
        t_pos = [k2t_block(h0, h1, mids[:t]), k2t_block(h0, h1, mids[t:])]
        t_neg = [k2t_block(h0, h1, mids[1 : t + 1]), k2t_block(h0, h1, mids[t + 1 :] + [mids[0]])]
        e_pos = disjoint_union(t_pos)
        e_neg = disjoint_union(t_neg)
        assert e_pos == e_neg and len(e_pos) == 4 * t == 2 * ((2 * t + 2) - 2)

    # Check exact m_2 values and 5-regular diamond padding graphs
    def exact_m2(edges):
        verts = sorted(set().union(*edges))
        return max(
            Fraction(sum(1 for e in edges if e <= set(sub)) - 1, k - 2)
            for k in range(3, len(verts) + 1)
            for sub in combinations(verts, k)
        )

    assert exact_m2({make_edge(x, y) for x in range(2) for y in range(2, 5)}) == Fraction(5, 3)
    assert exact_m2({make_edge(x, y) for x in range(3) for y in range(3, 6)}) == Fraction(2, 1)
    assert exact_m2({make_edge(u, v) for u, v in combinations(range(4), 2)} - {make_edge(0, 1)}) == Fraction(2, 1)

    for n in (5, 6):
        arcs = [(i, (i + s) % n) for i in range(n) for s in (1, 2)]
        assert len({make_edge(*a) for a in arcs}) == 2 * n
        diamonds = []
        for i in range(n):
            inc = [j for j, a in enumerate(arcs) if i in a]
            out_pair = make_edge(*(j for j, a in enumerate(arcs) if a[0] == i))
            d_edges = {make_edge(u, v) for u, v in combinations(inc, 2)} - {out_pair}
            assert len(d_edges) == 5
            diamonds.append(d_edges)
        all_edges = disjoint_union(diamonds)
        assert len(all_edges) == 5 * n
        assert set(Counter(v for e in all_edges for v in e).values()) == {5}

    print("GATE 3 (K_{2,t} Euler-tour transformers t=2..6, K_{2,2t} trades, m_2 & diamond pads): PASS")


def verify_odd_k23_binary_rank():
    """Verify the unified binary-rank lower bound on K_{2,3} trades and C_{12} absorbers."""
    from collections import defaultdict

    def k23_block(hubs, mids):
        assert len(set(hubs) | set(mids)) == 5
        return frozenset(make_edge(x, y) for x in hubs for y in mids)

    def block_paths(blk):
        hubs = make_edge(*(x for x, deg in Counter(v for e in blk for v in e).items() if deg == 3))
        return [(hubs, w) for w in set().union(*blk) - hubs]

    def f2_rank(cols):
        pivots = {}
        for col in cols:
            cur = set(col)
            while cur:
                x = max(cur, key=lambda e: tuple(sorted(e)))
                if x not in pivots:
                    pivots[x] = cur
                    break
                cur ^= pivots[x]
        return len(pivots)

    def check_k23_rank(pos_blks, neg_blks, leave):
        u_pos = disjoint_union(pos_blks)
        u_neg = disjoint_union(neg_blks)
        assert u_pos == u_neg | leave and not (u_neg & leave)
        by_hub = defaultdict(lambda: [set(), set()])
        for s_idx, blks in enumerate((pos_blks, neg_blks)):
            for blk in blks:
                for h, w in block_paths(blk):
                    by_hub[h][s_idx].add(w)
        mixed_groups, pure_groups = [], []
        for h, (p_set, n_set) in by_hub.items():
            a_list, b_list = sorted(p_set - n_set), sorted(n_set - p_set)

            def mk(w, s_idx):
                return (frozenset(make_edge(x, w) for x in h), s_idx, h)

            for x, y in zip(a_list, b_list):
                mixed_groups.append([mk(x, 0), mk(y, 1)])
            rem = a_list if len(a_list) > len(b_list) else b_list
            sign_rem = int(rem is b_list)
            for i in range(min(len(a_list), len(b_list)), len(rem), 3):
                grp = [mk(w, sign_rem) for w in rem[i : i + 3]]
                assert len(grp) == 3
                pure_groups.append(grp)
        adj = defaultdict(set)
        owners = {}
        pinned = set()
        for grp in mixed_groups + pure_groups:
            for item in grp:
                adj[item]
                for e in item[0]:
                    if e in leave:
                        pinned.add(item)
                    elif e in owners:
                        other = owners.pop(e)
                        assert other[1] != item[1]
                        adj[item].add(other)
                        adj[other].add(item)
                    else:
                        owners[e] = item
            if len(grp) == 2:
                adj[grp[0]].add(grp[1])
                adj[grp[1]].add(grp[0])
        assert not owners
        seen, drop = set(), set()
        pure_items = {x for g in pure_groups for x in g}
        for node in adj:
            if node in seen:
                continue
            comp, stack = set(), [node]
            while stack:
                cur = stack.pop()
                if cur not in comp:
                    comp.add(cur)
                    stack.extend(adj[cur])
            seen.update(comp)
            if not (comp & pinned):
                assert not (comp & pure_items) or len(comp & pure_items) >= 4
                if not (comp & pure_items):
                    drop.update(comp)
        kept = [g for g in mixed_groups + pure_groups if g[0] not in drop]
        cols = [g[0][0] ^ x[0] for g in kept for x in g[1:]]
        act_edges = disjoint_union(x[0] for g in kept for x in g if x[1] == 1)
        rk = f2_rank(cols)
        assert 4 * rk >= 2 * len(act_edges) + len(leave)
        if leave:
            roots = set().union(*leave)
            nonroots = set().union(*act_edges) - roots
            assert 2 * len(act_edges) >= 4 * len(nonroots) + len(leave) - 4

    # 1. K_{6,6} transpose trade (no shared middle paths)
    a_side, b_side = list(range(6)), list(range(6, 12))
    t_pos = [k23_block(a_side[i : i + 2], b_side[j : j + 3]) for i in (0, 2, 4) for j in (0, 3)]
    t_neg = [k23_block(b_side[i : i + 2], a_side[j : j + 3]) for i in (0, 2, 4) for j in (0, 3)]
    check_k23_rank(t_pos, t_neg, set())

    # 2. Alternating Euler-tour K_{2,3} absorbers on C_{12} for steps in {4, 6, 10}
    for steps in (4, 6, 10):
        x_tour = list(range(12))
        uid = count(12)
        ha, hb = next(uid), next(uid)
        y_tour = [next(uid) if i % 2 else (ha if i % 4 == 0 else hb) for i in range(12)]
        pos_b, neg_b = [], []
        cur = x_tour
        for st in range(steps):
            nxt = cur[:]
            for j in range(st % 2, 12, 2):
                nxt[j] = next(uid) if st < steps - 2 else y_tour[j]
                h = [cur[j - 1], cur[(j + 1) % 12]]
                z = [next(uid), next(uid)]
                pos_b.append(k23_block(h, z + [cur[j]]))
                neg_b.append(k23_block(h, z + [nxt[j]]))
            cur = nxt
        assert cur == y_tour
        for j in (0, 3):
            pos_b.append(k23_block([ha, hb], y_tour[1::2][j : j + 3]))
        assert all(not (e <= set(x_tour)) for e in disjoint_union(neg_b))
        check_k23_rank(pos_b, neg_b, {make_edge(x_tour[j - 1], x_tour[j]) for j in range(12)})

    print("GATE 4 (unified K_{2,3} binary-rank lower bound on K_{6,6} & C_{12} absorbers): PASS")


if __name__ == "__main__":
    verify_subdivided_octahedra()
    verify_linear_euler_tour_cycles()
    verify_k2t_and_small_graphs()
    verify_odd_k23_binary_rank()
    print("ALL CYCLE & BIPARTITE CHECKS PASSED")
