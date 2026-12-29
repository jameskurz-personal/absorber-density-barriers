#!/usr/bin/env python3
"""Deterministic verification for the all-q mixed-trade stability gap and linear strip star transformers.

Covers:
  1. Both parametric b=1 mixed-trade sharpness witness families for q = 4..14:
     - Original two-star-array family: v = q+2+2(q-1)^2, e = (4q-1)*C(q,2)
     - Smaller d x (d-1) family:      v = q+2+2(q-1)(q-2), e = (4q-5)*C(q,2)
     Verifies simplicity, edge-connectedness, exact b = 1 residual count, and 2e - 2qv = q(q-7).
  2. Exhaustive local reciprocal-credit profile verification for q = 9..40 (335,160 profiles).
  3. Linear O_q(h) strip star transformers for q = 4..7 and heights h in {2, 4, 8}:
     Verifies d-regularity, bipartiteness, both exact K_q-decompositions, independent roots,
     and exact max-flow rooted density <= q + 1/(2(h-1)).

Run: python3 -B -W error verify_mixed_and_strips.py
"""
from collections import deque
from fractions import Fraction
from itertools import combinations, count


def make_edge(*xs):
    assert len(xs) == len(set(xs))
    return frozenset(xs)


def clique_edges(verts):
    return {make_edge(u, v) for u, v in combinations(verts, 2)}


def disjoint_union(parts):
    out = set()
    for p in parts:
        assert out.isdisjoint(p)
        out.update(p)
    return out


def rooted_closure(edges, roots, bound):
    """Return max(den * e(W) - num * |W \\ roots|) via exact integer Dinic max-flow."""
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


def check_graph_trade(pos_blocks, neg_blocks):
    assert pos_blocks.isdisjoint(neg_blocks)
    pos_edges = disjoint_union(clique_edges(b) for b in pos_blocks)
    neg_edges = disjoint_union(clique_edges(b) for b in neg_blocks)
    assert pos_edges == neg_edges

    pos_owner = {e: b for b in pos_blocks for e in clique_edges(b)}
    neg_owner = {e: b for b in neg_blocks for e in clique_edges(b)}

    start = next(iter(pos_blocks))
    stack = [start]
    seen = set()
    while stack:
        blk = stack.pop()
        if blk in seen:
            continue
        seen.add(blk)
        opp = neg_owner if blk in pos_blocks else pos_owner
        for e in clique_edges(blk):
            stack.append(opp[e])

    assert len(seen) == len(pos_blocks) + len(neg_blocks), "trade is not edge-connected"
    return pos_edges


def verify_mixed_witnesses():
    uid = count()
    for q in range(4, 15):
        d = q - 1
        core = [next(uid) for _ in range(q - 2)]
        a, b, x, y = [next(uid) for _ in range(4)]
        for family in ("smaller", "original"):
            old = family == "original"
            pos = {make_edge(*core, a, b)}
            neg = {make_edge(*core, x, y)}
            for u, v, leaves in [(a, x, core + [b]), (b, y, core + [x])]:
                cols_count = d if old else d - 1
                rows = [[next(uid) for _ in range(cols_count)] for _ in range(d)]
                for col in zip(*rows):
                    pos.add(make_edge(u, *col))
                    neg.add(make_edge(v, *col))
                if old:
                    diag = [row.pop(i) for i, row in enumerate(rows)]
                    pos.add(make_edge(v, *diag))
                    neg.add(make_edge(u, *diag))
                for row, leaf in zip(rows, leaves):
                    pos.add(make_edge(v, leaf, *row))
                    neg.add(make_edge(u, leaf, *row))
            edges = check_graph_trade(pos, neg)
            residual_pos = sum(max(len(p & n) for n in neg) < d for p in pos)
            residual_neg = sum(max(len(n & p) for p in pos) < d for n in neg)
            assert residual_pos == 1 and residual_neg == 1
            v_cnt = len(set().union(*edges))
            e_cnt = len(edges)
            exp_v = (q + 2 + 2 * d * d) if old else (q + 2 + 2 * d * (d - 1))
            exp_e = ((4 * q - 1) if old else (4 * q - 5)) * (q * (q - 1) // 2)
            assert v_cnt == exp_v and e_cnt == exp_e
            assert 2 * e_cnt - 2 * q * v_cnt == q * (q - 7)
    print("GATE 1 (mixed-trade sharpness witnesses q=4..14, both families): PASS")


def verify_reciprocal_credit_profiles():
    checked = 0
    for q in range(9, 41):
        for b in range(2, q + 2):
            for r in range(0, q - 1):
                for h in range(b + (1 if r <= 3 else 0)):
                    if h > 0 and r < 2:
                        continue
                    u = max(0, q - 1 - h * (r - 1), (r - h) if r >= 4 else 0, 2 if h == 1 else 0)
                    g = 1 - Fraction(2, max(h, 1)) + Fraction(u, 2)
                    if h == 0:
                        g = min(g, Fraction(q - 7, 2))
                    n_pts = q if r <= 3 else (q - r)
                    assert n_pts * g >= 1 + Fraction(q - 7, b)
                    checked += 1
    assert checked == 335160
    print(f"GATE 2 (mixed-trade reciprocal credit profiles q=9..40, {checked} profiles): PASS")


def verify_linear_strip_transformers():
    uid = count()
    tested = 0
    for q in range(4, 8):
        d = q - 1
        width = d * (d - 1)
        for h in (2, 4, 8):
            g_edges = set()
            roots = []

            def connect(left, right, deg):
                for i, u in enumerate(left):
                    for j in range(deg):
                        g_edges.add(make_edge(u, right[(i + j) % width]))

            last_left = None
            for side in range(2):
                origin = next(uid)
                roots.append(origin)
                lvl1 = [next(uid) for _ in range(d)]
                lvl = [next(uid) for _ in range(width)]
                g_edges.update(make_edge(origin, x) for x in lvl1)
                g_edges.update(make_edge(x, lvl1[i // (d - 1)]) for i, x in enumerate(lvl))
                deg = d - 1
                for _ in range(2, h):
                    nxt = [next(uid) for _ in range(width)]
                    connect(lvl, nxt, deg)
                    lvl = nxt
                    deg = d - deg
                if side == 0:
                    last_left = lvl
                else:
                    connect(last_left, lvl, deg)

            all_v = set().union(*g_edges)
            inc = {v: [e for e in g_edges if v in e] for v in all_v}
            assert all(len(es) == d for es in inc.values()), "base graph not d-regular"

            # Verify bipartiteness via BFS from roots[0]
            color = {roots[0]: 0}
            order = [roots[0]]
            for u in order:
                for e in inc[u]:
                    v = next(iter(e - {u}))
                    if v not in color:
                        color[v] = 1 - color[u]
                        order.append(v)
                    assert color[u] != color[v]
            assert len(color) == len(all_v)

            # Build line-graph star transformer
            e_to_pt = {e: next(uid) for e in g_edges}
            cx, cy = next(uid), next(uid)
            leaf_pts = {e_to_pt[e] for e in inc[roots[0]]}
            root_set = leaf_pts | {cx, cy}

            t_edges = disjoint_union(
                clique_edges([e_to_pt[e] for e in inc[v]])
                for v in order[1:]
            )
            t_edges |= {
                make_edge(center, pt)
                for pt in e_to_pt.values()
                if pt not in root_set
                for center in (cx, cy)
            }
            assert all(not (e <= root_set) for e in t_edges), "roots not independent"

            # Verify both exact K_q decompositions
            for bit in (0, 1):
                decomp = [
                    clique_edges([(cx, cy)[color[v] ^ bit]] + [e_to_pt[e] for e in inc[v]])
                    for v in order[1:]
                ]
                star = {make_edge((cx, cy)[1 - bit], pt) for pt in leaf_pts}
                assert disjoint_union(decomp) == (t_edges | star)

            bound = q + Fraction(1, 2 * (h - 1))
            assert rooted_closure(t_edges, root_set, bound) == 0
            tested += 1
    assert tested == 12
    print(f"GATE 3 (linear O_q(h) strip star transformers q=4..7, h=2,4,8; {tested} instances): PASS")


if __name__ == "__main__":
    verify_mixed_witnesses()
    verify_reciprocal_credit_profiles()
    verify_linear_strip_transformers()
    print("ALL MIXED-TRADE & LINEAR-STRIP CHECKS PASSED")
