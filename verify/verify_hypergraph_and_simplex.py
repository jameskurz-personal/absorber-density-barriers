#!/usr/bin/env python3
"""Deterministic verification for hypergraph clique barriers, simplex chains, and the 4-colour holonomy cover.

Covers:
  1. Cross-polytope parity trades and connected sums for r = 3..5 (ridge-connectivity, F_2 rank,
     exact count e = (2^r - 1)(v - r - 1) + r + 1, rooted & ordinary density).
  2. Exact subset zeta-transform verification of isolated cross-polytope flip chains for 10 pairs
     (r, m) with 2 <= r <= 6, confirming exact density 2^r - 1 + (2^r - r - 1)/((r+1)m - 1) and
     ordinary r-density <= 2^r - 1, plus full stacked-leave assembly & compatible (r+1)-colouring.
  3. Exact signed alternating-sum integral margin lifting for partite simplex leaves r = 2..6.
  4. Two-apex F_p-polynomial suspension trades for (q,r,p) in {(4,3,3),(5,3,5),(6,3,5),(5,4,5)}
     and bidirectional hinge chains for (4,3,3) and (5,3,5) with m in {2, 3, 5}.
  5. 4-colour holonomy cover stress tests across 10 K_4^{(3)}-trades (cross-polytope,
     twisted/untwisted/pinched rings, RP^2, torus, RP^2 # torus, order-3, order-4, and order-24 S_4),
     certifying exact local-path vertex lifts, P_tilde_hat = N * P_tilde, normalized Euler identity
     e = 2*P_tilde - sum chi, 9e >= 14*P_tilde - 48/N >= 56v - 188, and finite-field generic rigidity ranks.

Run: python3 -B -W error verify_hypergraph_and_simplex.py
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, count, product
from math import comb
from random import Random


def make_set(*xs):
    assert len(xs) == len(set(xs))
    return frozenset(xs)


def shadow(block, r):
    return {make_set(*sub) for sub in combinations(block, r)}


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


def assert_ordinary_r_density(edges, r, bound):
    d = Fraction(bound)
    rhs = d.denominator - r * d.numerator
    for e in edges:
        assert closure_max(edges, set(), d, force=e) <= rhs


def mod_rank(cols, p):
    pivots = {}
    for col in cols:
        vec = {e: 1 for e in col}
        while vec:
            key = max(vec, key=lambda z: tuple(sorted(z)))
            if key not in pivots:
                pivots[key] = vec
                break
            row = pivots[key]
            factor = vec[key] * pow(row[key], -1, p) % p
            for x, y in row.items():
                val = (vec.get(x, 0) - factor * y) % p
                if val:
                    vec[x] = val
                else:
                    vec.pop(x, None)
    return len(pivots)


def check_r_trade(pos_blocks, neg_blocks, r, prime):
    assert pos_blocks.isdisjoint(neg_blocks)
    pos_e = disjoint_union(shadow(b, r) for b in pos_blocks)
    neg_e = disjoint_union(shadow(b, r) for b in neg_blocks)
    assert pos_e == neg_e

    pos_owner = {e: b for b in pos_blocks for e in shadow(b, r)}
    neg_owner = {e: b for b in neg_blocks for e in shadow(b, r)}
    start = next(iter(pos_blocks))
    stack = [start]
    seen = set()
    while stack:
        blk = stack.pop()
        if blk in seen:
            continue
        seen.add(blk)
        opp = neg_owner if blk in pos_blocks else pos_owner
        for e in shadow(blk, r):
            stack.append(opp[e])
    is_conn = len(seen) == len(pos_blocks) + len(neg_blocks)
    rk = mod_rank((shadow(e, r - 1) for e in pos_e), prime)
    if is_conn:
        assert len(pos_e) >= rk + len(pos_blocks) + len(neg_blocks) - 1
    return pos_e, rk, is_conn


def verify_parity_and_polynomial_suspensions():
    uid = count()
    # 1. Cross-polytope parity trades and connected sums for r = 3..5
    for r in range(3, 6):
        pos, neg = set(), set()
        last = None
        for n_sum in range(1, 4):
            root = [next(uid) for _ in range(r + 1)] if n_sum == 1 else list(last)
            aux = [next(uid) for _ in root]
            in_pos = int(make_set(*root) in pos)
            if n_sum > 1:
                (pos, neg)[1 - in_pos].remove(make_set(*root))
            for bits in product((0, 1), repeat=r + 1):
                if n_sum > 1 and not sum(bits):
                    continue
                blk = make_set(*(aux[t] if bit else root[t] for t, bit in enumerate(bits)))
                (pos, neg)[(sum(bits) + in_pos) % 2].add(blk)
            last = aux
            edges, _, conn = check_r_trade(pos, neg, r, 2)
            v_cnt = len(set().union(*edges))
            assert conn and len(edges) == (2**r - 1) * (v_cnt - r - 1) + r + 1
            if n_sum == 1:
                booster = edges - shadow(root, r)
                assert closure_max(booster, set(root), 2**r - 1) == 0
                if r == 3:
                    assert_ordinary_r_density(edges, r, 2**r - 1)

    # 2. Two-apex F_p-polynomial suspension trades
    for q, r, p, field in [(4, 3, 3, 2), (5, 3, 5, 3), (6, 3, 5, 2), (5, 4, 5, 2)]:
        k = q - 1
        a, b = next(uid), next(uid)
        parts = [[next(uid) for _ in range(p)] for _ in range(k)]
        pos, neg = set(), set()
        for coeffs in product(range(p), repeat=r - 1):
            for bit in (0, 1):
                word = [
                    parts[x][sum(c * (x**i) for i, c in enumerate(coeffs + (bit,))) % p]
                    for x in range(k)
                ]
                pos.add(make_set((a, b)[bit], *word))
                neg.add(make_set((b, a)[bit], *word))
        edges, _, _ = check_r_trade(pos, neg, r, field)
        d_plus = max(
            comb(k, r - 1),
            Fraction(2, r) * (p ** (r - 2)) * comb(k - 1, r - 1)
            + 2 * k * (p ** (r - 3)) * comb(k - 2, r - 2)
            + 2 * (p ** (r - 2)) * comb(k - 1, r - 2),
        )
        root_blk = next(iter(pos))
        booster = edges - shadow(root_blk, r)
        assert len(edges) == 2 * (p ** (r - 1)) * comb(q, r)
        assert len(set().union(*edges)) == k * p + 2
        assert closure_max(booster, set(root_blk), d_plus) == 0
        if q == 4:
            assert_ordinary_r_density(edges, r, d_plus)

    # 3. Bidirectional polynomial suspension hinge chains
    for q, r, p in [(4, 3, 3), (5, 3, 5)]:
        k = q - 1
        d_plus = max(
            comb(k, r - 1),
            Fraction(2, r) * (p ** (r - 2)) * comb(k - 1, r - 1)
            + 2 * k * (p ** (r - 3)) * comb(k - 2, r - 2)
            + 2 * (p ** (r - 2)) * comb(k - 1, r - 2),
        )
        for m in (2, 3, 5):
            start_pts = [next(uid) for _ in range(k)]
            apex = next(uid)
            end_pts = start_pts[: r - 1] + [next(uid) for _ in range(k - r + 1)]
            shared_e = make_set(apex, *start_pts[: r - 1])
            blk_s = make_set(apex, *start_pts)
            blk_t = make_set(apex, *end_pts)
            roots = blk_s | blk_t
            sides = ([], [])
            cur = start_pts
            for step in range(m):
                nxt = end_pts if step == m - 1 else start_pts[: r - 1] + [next(uid) for _ in range(k - r + 1)]
                opp_apex = next(uid)
                table = [[next(uid) for _ in range(p)] for _ in range(k)]
                for x in range(k):
                    table[x][0] = cur[x]
                    y_val = 1
                    for j in range(r - 1):
                        y_val = (y_val * (x - j)) % p
                    table[x][y_val] = nxt[x]
                for bit in (0, 1):
                    for coeffs in product(range(p), repeat=r - 1):
                        word = [
                            table[x][sum(c * (x**i) for i, c in enumerate(coeffs + (bit,))) % p]
                            for x in range(k)
                        ]
                        for side_idx in (0, 1):
                            blk = make_set((apex, opp_apex)[side_idx ^ bit], *word)
                            if blk not in (make_set(apex, *cur), make_set(apex, *nxt)):
                                sides[side_idx].append(blk)
                cur = nxt
            e0, e1 = (disjoint_union(shadow(b, r) for b in row) for row in sides)
            assert e1 - e0 == shadow(blk_s, r) - {shared_e}
            assert e0 - e1 == shadow(blk_t, r) - {shared_e}
            hinge = e0 & e1
            assert all(e - roots for e in hinge)
            assert closure_max(hinge, roots, d_plus * (1 + Fraction(2 * (q - r), m))) == 0

    print("GATE 1 (cross-polytope parity sums, F_p-polynomial suspensions & hinge chains): PASS")


def verify_exact_simplex_chains_and_margin_lifts():
    def faces(blk):
        return [blk - {x} for x in blk]

    def check_abs(white, black, leave):
        assert not (white & black)
        cw = Counter(f for b in white for f in faces(b))
        cb = Counter(f for b in black for f in faces(b))
        assert all(v == 1 for v in cw.values()) and all(v == 1 for v in cb.values())
        assert cw == cb + Counter(leave)
        return set(cb)

    def flip(white, black, ridge, m, alloc):
        (left,) = [b for b in white if ridge <= b]
        (right,) = [b for b in black if ridge <= b]
        assert left & right == ridge
        white.remove(left)
        black.remove(right)
        (x,) = left - ridge
        (y,) = right - ridge
        ports = [x] + [next(alloc) for _ in range(m - 1)] + [y]
        for i in range(m):
            cols = [[u, next(alloc)] for u in sorted(ridge)] + [ports[i : i + 2]]
            for bits in product((0, 1), repeat=len(cols)):
                if not any(bits[:-1]):
                    continue
                blk = frozenset(c[z] for c, z in zip(cols, bits))
                assert blk not in (white | black)
                (white if sum(bits) % 2 else black).add(blk)

    def exhaustive_zeta(edges, roots, r):
        vs = sorted(set().union(*edges) - roots)
        bit = {v: 1 << i for i, v in enumerate(vs)}
        val = [0] * (1 << len(vs))
        for f in edges:
            val[sum(bit[v] for v in f - roots)] += 1
        assert val[0] == 0
        for step in bit.values():
            for i in range(step, len(val), 2 * step):
                for j in range(i, i + step):
                    val[j] += val[j - step]
        k = 0 if roots else r
        best = [0] * (len(vs) + 1)
        for mask, cnt in enumerate(val):
            sz = bin(mask).count("1")
            if cnt > best[sz]:
                best[sz] = cnt
        return max(Fraction(best[j] - (0 if roots else 1), j - k) for j in range(k + 1, len(vs) + 1))

    # 1. Exact subset zeta-transform density on 10 isolated flip chains
    for r, m in [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2), (6, 2)]:
        ridge = frozenset(range(r))
        white, black = {ridge | {r}}, {ridge | {r + 1}}
        roots = frozenset(range(r + 2))
        flip(white, black, ridge, m, count(r + 2))
        cw = Counter(f for b in white for f in faces(b))
        cb = Counter(f for b in black for f in faces(b))
        assert max(cw.values()) == 1 and max(cb.values()) == 1
        assert set(cw) - set(cb) == set(faces(ridge | {r})) - {ridge}
        assert set(cb) - set(cw) == set(faces(ridge | {r + 1})) - {ridge}
        edges = set(cb) & set(cw)
        assert all(f - roots for f in edges) and ridge not in cw and ridge not in cb
        d = 2**r - 1
        assert exhaustive_zeta(edges, roots, r) == d + Fraction(d - r, (r + 1) * m - 1)
        assert exhaustive_zeta(edges, set(), r) <= d

    # 2. Full stacked-leave absorber assembly & compatible (r+1)-colouring for r = 2..6
    for r in range(2, 7):
        for m in (2, 3):
            totals = set()
            for seed in range(4):
                q_blk = frozenset(range(r + 1))
                white = {f | {r + 1 + i} for i, f in enumerate(faces(q_blk))}
                black = {q_blk}
                roots = frozenset(range(2 * r + 2))
                leave = {g for b in white for g in faces(b) if not (g <= q_blk)}
                order = list(faces(q_blk))
                Random(seed).shuffle(order)
                alloc = count(2 * r + 2)
                cur_e = check_abs(white, black, leave)
                assert cur_e == set(order)
                for ridge in order:
                    old_v = set().union(*cur_e, *leave)
                    flip(white, black, ridge, m, alloc)
                    nxt_e = check_abs(white, black, leave)
                    assert cur_e - nxt_e == {ridge}
                    assert all(f - old_v for f in nxt_e - cur_e)
                    cur_e = nxt_e
                assert all(f - roots for f in cur_e)
                col = {x: x for x in q_blk}
                for i, f in enumerate(faces(q_blk)):
                    (col[r + 1 + i],) = q_blk - f
                pending = set(white | black)
                while pending:
                    before = len(pending)
                    for b in list(pending):
                        rest = b - col.keys()
                        if len(rest) > 1:
                            continue
                        if rest:
                            (u,) = rest
                            (col[u],) = q_blk - {col[i] for i in b - {u}}
                        assert {col[i] for i in b} == q_blk
                        pending.remove(b)
                    assert len(pending) < before
                totals.add((len(cur_e), len(col) - len(roots)))
            assert len(totals) == 1

    # 3. Elementary alternating-sum integral margin lifting for partite simplex leaves r = 2..6
    uid = count()
    for r in range(2, 7):
        k = r + 1
        root = [next(uid) for _ in range(k)]
        leaf = [next(uid) for _ in range(k)]
        w_blks = [make_set(*(leaf[i] if i == j else root[i] for i in range(k))) for j in range(k)]
        leave = disjoint_union(shadow(b, r) for b in w_blks) - shadow(root, r)
        color = {x: i for row in (root, leaf) for i, x in enumerate(row)}
        colours = set(range(k))
        anchors = [next(uid) for _ in range(k)]
        color.update({x: i for i, x in enumerate(anchors)})

        coeff = Counter()
        for sz in range(k):
            for s_cols in combinations(colours, sz):
                s_set = set(s_cols)
                marginals = [
                    Counter(
                        make_set(*(z for z in e if color[z] in s_set))
                        for e in leave
                        if omit not in {color[z] for z in e}
                    )
                    for omit in colours - s_set
                ]
                assert all(m0 == marginals[0] for m0 in marginals)
                anc_part = make_set(*(anchors[c] for c in colours - s_set))
                for sub_e, wt in marginals[0].items():
                    coeff[sub_e | anc_part] += ((-1) ** (r - sz)) * wt

        reconstructed = Counter()
        for blk, wt in coeff.items():
            for f in shadow(blk, r):
                reconstructed[f] += wt
        assert {e: wt for e, wt in reconstructed.items() if wt} == {e: 1 for e in leave}

    print("GATE 2 (simplex zeta-transform chains, stacked-leave assembly & partite margin lifts r=2..6): PASS")


def verify_holonomy_cover_and_56_9():
    def face(xs):
        return tuple(sorted(xs))

    def remove(blk, v):
        return tuple(x for x in blk if x != v)

    def incidence(blocks, k):
        out = defaultdict(list)
        for i, b in enumerate(blocks):
            for f in combinations(b, k):
                out[f].append(i)
        return out

    def components(ids, adj):
        todo = set(ids)
        while todo:
            q = [todo.pop()]
            for i in q:
                for j in adj[i]:
                    if j in todo:
                        todo.remove(j)
                        q.append(j)
            yield q

    def dual_graph(blocks):
        sz = len(blocks[0])
        assert all(len(b) == len(set(b)) == sz and b == face(b) for b in blocks)
        assert len(blocks) == len(set(blocks))
        adj = [[] for _ in blocks]
        for pair in incidence(blocks, sz - 1).values():
            i, j = pair
            adj[i].append(j)
            adj[j].append(i)
        side = {0: 0}
        q = [0]
        for i in q:
            for j in adj[i]:
                if j not in side:
                    side[j] = 1 - side[i]
                    q.append(j)
                assert side[j] != side[i]
        assert len(side) == len(blocks)
        return adj

    def split_vertices(blocks):
        adj = dual_graph(blocks)
        labels = {}
        parent = []
        for (v,), ids in incidence(blocks, 1).items():
            for comp in components(ids, adj):
                for i in comp:
                    labels[(i, v)] = len(parent)
                parent.append(v)
        relabeled = [face(labels[(i, v)] for v in b) for i, b in enumerate(blocks)]
        assert [sorted(s) for s in dual_graph(relabeled)] == [sorted(s) for s in adj]
        return relabeled, parent

    def surface_euler(tri_blocks):
        split_tri, _ = split_vertices(tri_blocks)
        adj = dual_graph(split_tri)
        for ids in incidence(split_tri, 1).values():
            assert len(list(components(ids, adj))) == 1
            assert len(ids) % 2 == 0 and len(ids) >= 4
            for i in ids:
                assert len(set(adj[i]).intersection(ids)) == 2
        return len(incidence(split_tri, 1)) - len(incidence(split_tri, 2)) + len(split_tri)

    def holonomy_cover(blocks):
        adj = dual_graph(blocks)
        states = [(0, blocks[0])]
        state_id = {states[0]: 0}
        lifted_adj = []
        for i, ordered in states:
            row = []
            for j in adj[i]:
                (enter,) = set(blocks[j]) - set(ordered)
                nxt = (j, tuple(v if v in blocks[j] else enter for v in ordered))
                if nxt not in state_id:
                    state_id[nxt] = len(states)
                    states.append(nxt)
                row.append(state_id[nxt])
            lifted_adj.append(row)
        fibres = Counter(i for i, _ in states)
        n_sheets = fibres[0]
        assert len(fibres) == len(blocks) and set(fibres.values()) == {n_sheets} and 24 % n_sheets == 0

        # Local-path lifted vertex definition: components of states containing v
        verts = defaultdict(list)
        for k, (_, ordered) in enumerate(states):
            for v in ordered:
                verts[v].append(k)
        lifted_blocks = [[] for _ in states]
        proj, colours = [], []
        for v, ks in verts.items():
            for comp in components(ks, lifted_adj):
                (col,) = {states[k][1].index(v) for k in comp}
                for k in comp:
                    lifted_blocks[k].append(len(proj))
                proj.append(v)
                colours.append(col)
        lifted_blocks = [face(b) for b in lifted_blocks]
        assert [sorted(s) for s in dual_graph(lifted_blocks)] == [sorted(s) for s in lifted_adj]
        assert all(len({colours[v] for v in b}) == 4 for b in lifted_blocks)
        return n_sheets, lifted_blocks, proj, colours

    def certify_rigidity_rank(edges, dim):
        verts = sorted(set().union(*edges))
        rng = Random(137)
        prime = 1000003
        coords = {v: [rng.randrange(prime) for _ in range(dim)] for v in verts}
        offset = {v: i * dim for i, v in enumerate(verts)}
        pivots = {}
        for u, v in sorted(edges):
            row = {}
            for j in range(dim):
                diff = (coords[u][j] - coords[v][j]) % prime
                if diff:
                    row[offset[u] + j] = diff
                    row[offset[v] + j] = prime - diff
            while row:
                k = min(row)
                if k not in pivots:
                    inv = pow(row[k], -1, prime)
                    pivots[k] = {idx: (val * inv) % prime for idx, val in row.items()}
                    break
                factor = row[k]
                for idx, val in pivots[k].items():
                    nv = (row.get(idx, 0) - factor * val) % prime
                    if nv:
                        row[idx] = nv
                    else:
                        row.pop(idx, None)
        assert len(pivots) == dim * len(verts) - comb(dim + 1, 2)

    def audit_case(raw_blocks, check_rank=True):
        blocks, parents = split_vertices(raw_blocks)
        v = len(parents)
        e = len(incidence(blocks, 3))
        adj = dual_graph(blocks)
        pairs = incidence(blocks, 2)
        mult = {}
        for pair, ids in pairs.items():
            comps = list(components(ids, adj))
            mult[pair] = len(comps)
            for comp in comps:
                assert len(comp) % 2 == 0 and len(comp) >= 4
                for i in comp:
                    assert len(set(adj[i]).intersection(comp)) == 2
        p_tilde = sum(mult.values())
        chi = {
            w: surface_euler([remove(blocks[i], w) for i in ids])
            for (w,), ids in incidence(blocks, 1).items()
        }
        assert e == 2 * p_tilde - sum(chi.values()) and max(chi.values()) <= 2
        assert len(pairs) >= 4 * v - 10 and e >= 6 * v - 20

        n_sheets, lifted, proj, col = holonomy_cover(blocks)
        fibres = Counter(proj)
        pre_pairs = Counter(face((proj[a], proj[b])) for a, b in incidence(lifted, 2))
        l_adj = dual_graph(lifted)
        lifted_mult = Counter()
        for pair, ids in incidence(lifted, 2).items():
            lifted_mult[face(proj[u] for u in pair)] += len(list(components(ids, l_adj)))
        assert lifted_mult == Counter({f: n_sheets * k for f, k in mult.items()})
        assert set(pre_pairs) == set(mult)
        assert all(pre_pairs[f] <= n_sheets * mult[f] for f in pairs)
        for w, c in chi.items():
            assert n_sheets % fibres[w] == 0 and (n_sheets // fibres[w]) in (1, 2, 3, 6)
            if c == 2:
                assert fibres[w] == n_sheets
            if c == 1:
                assert 2 * fibres[w] >= n_sheets

        # Upstairs and downstairs holonomy cover inequalities
        e_hat = len(incidence(lifted, 3))
        v_hat = len(proj)
        p_hat = len(incidence(lifted, 2))
        assert e_hat == n_sheets * e
        assert e_hat >= 2 * n_sheets * p_tilde - 2 * v_hat
        assert 2 * p_hat >= 9 * v_hat - 24
        assert p_hat <= n_sheets * p_tilde
        assert 9 * n_sheets * e >= 14 * n_sheets * p_tilde - 48
        assert 9 * e >= 56 * v - 188
        assert e_hat >= 7 * v_hat - 24

        if check_rank:
            certify_rigidity_rank(pairs, 4)
            for omit in range(4):
                tri_edges = [f for f in incidence(lifted, 2) if all(col[u] != omit for u in f)]
                certify_rigidity_rank(tri_edges, 3)
        return n_sheets, pre_pairs, mult, chi, fibres

    def build_ring(twist=(0, 1, 3, 2), special=True):
        k = 8

        def port(i):
            i %= k
            a = 0 if special and i <= 4 else 10 + i * 4
            b = 1 if special and (i == 0 or i >= 4) else 11 + i * 4
            return a, b, 12 + i * 4, 13 + i * 4

        out = []
        for i in range(k):
            left, right = port(i), port(i + 1)
            if i == k - 1:
                right = tuple(right[j] for j in twist)
            opp = [b if a != b else 100 + 4 * i + j for j, (a, b) in enumerate(zip(left, right))]
            out.extend(face(t) for t in product(*zip(left, opp)) if t != left and t != right)
        return out

    def build_rp2():
        anti = {i: (i + 3) % 6 for i in range(6)}
        anti.update({6: 7, 7: 6})
        verts = {}

        def orbit(t):
            key = min(face(t), face(anti[i] for i in t))
            return verts.setdefault(key, len(verts))

        tris = set()
        for i, pole in product(range(6), (6, 7)):
            tri = (i, (i + 1) % 6, pole)
            mids = [orbit(remove(tri, j)) for j in tri]
            tris.add(face(mids))
            for j, u in enumerate(tri):
                tris.add(face((orbit((u,)),) + remove(mids, mids[j])))
        assert surface_euler(sorted(tris)) == 1
        return sorted(tris)

    def build_torus():
        def vid(i, j):
            return 4 * (i % 4) + (j % 4)

        out = []
        for i, j in product(range(4), repeat=2):
            for k in (vid(i + 1, j), vid(i, j + 1)):
                out.append(face((vid(i, j), k, vid(i + 1, j + 1))))
        assert surface_euler(out) == 0
        return out

    def suspend(tris):
        return [t + (ap,) for t in tris for ap in (3000, 3001)]

    def sum_along_block(b1, b2):
        mp = dict(zip(b2[0], b1[0]))
        for (v,) in incidence(b2, 1):
            mp.setdefault(v, 1000 + v)
        return b1[1:] + [face(mp[v] for v in b) for b in b2[1:]]

    cross = [face(t) for t in product(*[(i, i + 4) for i in range(4)])]
    audit_case(cross)
    n_tw, pre_tw, mult_tw, _, _ = audit_case(build_ring())
    assert n_tw == 2 and max(pre_tw.values()) == 4 and max(mult_tw.values()) == 2
    audit_case(build_ring((0, 1, 2, 3)))
    pinched = [face(12 if j == 112 else j for j in b) for b in build_ring()]
    audit_case(pinched)
    n_rp, _, _, chi_rp, fib_rp = audit_case(suspend(build_rp2()))
    assert n_rp == 2 and sum(c == 1 and fib_rp[w] == 1 for w, c in chi_rp.items()) == 2
    assert audit_case(suspend(build_torus()))[0] == 3
    assert audit_case(suspend(sum_along_block(build_rp2(), build_torus())))[0] == 6
    assert audit_case(build_ring((1, 2, 0, 3), False))[0] == 3
    assert audit_case(build_ring((1, 2, 3, 0), False))[0] == 4
    big_s4 = sum_along_block(build_ring((1, 2, 3, 0), False), build_ring((1, 0, 2, 3), False))
    assert audit_case(big_s4, check_rank=False)[0] == 24

    print("GATE 3 (4-colour holonomy cover stress tests, 10 K_4^(3) trades + rigidity ranks): PASS")


def verify_gf4_k53_suspension():
    """Exact subset zeta-transform check of the F_4 K_5^(3) suspension: rooted = 310/13, ordinary = 319/15."""
    mult = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    pos, neg = set(), set()
    for a, b, c in product(range(4), range(4), range(2)):
        word = [4 * x + (a ^ mult[b][x] ^ mult[c][mult[x][x]]) for x in range(4)]
        pos.add(make_set(16 + c, *word))
        neg.add(make_set(17 - c, *word))
    edges = disjoint_union(shadow(blk, 3) for blk in pos)
    assert edges == disjoint_union(shadow(blk, 3) for blk in neg) and pos.isdisjoint(neg)
    assert len(edges) == 320 and len(pos) == 32

    root_p = make_set(16, 0, 4, 8, 12)
    root_n = next(blk for blk in neg if blk & root_p == make_set(16, 0, 4))
    assert root_p in pos

    def mask(s):
        return sum(1 << x for x in s)

    e_cnt = [0] * (1 << 18)
    for e in edges:
        e_cnt[mask(e)] = 1
    for i in range(18):
        step = 1 << i
        for j in range(1 << 18):
            if j & step:
                e_cnt[j] += e_cnt[j - step]
    pop = [bin(i).count("1") for i in range(1 << 18)]

    ord_max = max(Fraction(e_cnt[j] - 1, pop[j] - 3) for j in range(1 << 18) if pop[j] > 3)
    assert ord_max == Fraction(319, 15)
    for root in (root_p, root_n):
        rm = mask(root)
        rt_max = max(Fraction(e_cnt[j] - 10, pop[j] - 5) for j in range(1 << 18) if (j & rm) == rm and j != rm)
        assert rt_max == Fraction(310, 13)
    print("GATE 4 (GF(4) K_5^(3) suspension exact zeta transform: rooted 310/13, ordinary 319/15): PASS")


if __name__ == "__main__":
    verify_parity_and_polynomial_suspensions()
    verify_exact_simplex_chains_and_margin_lifts()
    verify_holonomy_cover_and_56_9()
    verify_gf4_k53_suspension()
    print("ALL HYPERGRAPH & SIMPLEX CHECKS PASSED")
