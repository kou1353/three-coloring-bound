"""Exact certificates and finite adversarial tests. Run with ordinary Python 3.10+."""

from fractions import Fraction as F
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, product
from math import ceil

SCALE = 131072
BASE = F(5281, 4000)
CSP = F(2729, 2000)
MOMENT = F(178, 243)
STRUCTURE = (
    (0, 0, 0, -1, 0, 1, 0, 0),
    (4, 2, -1, 0, 0, 0, 0, 0),
    (0, 0, -2, 1, 0, 0, 0, 0),
    (-8, 0, 0, 0, 0, 1, 0, 0),
    (0, 0, 0, -2, 1, -1, 0, 0),
    (0, 0, 0, 0, -1, -1, 1, 0),
    (0, 0, -1, 0, 0, 0, 0, 2),
)
ROWS = (
    (207745, 131072, 0, 58770, 56037, -2733, -683, 0),
    (207745, 131072, 76607, 0, 34625, 30946, 0, 54534),
    (207745, 131072, 138430, 0, 0, -3678, 34625, -69114),
)
DEN = 35109561378
ETA = (30627094690, 2505509209, 1976957479)
XI = (
    32070392505062,
    1378756887048461,
    0,
    8194796820191,
    6170953701966,
    47533847037105,
    0,
)
Z = 1844366654840294


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def log_box(x, low, high):
    """Prove low <= SCALE log2(x) <= high by two integer comparisons."""
    num = x.numerator**SCALE
    den = x.denominator**SCALE
    check(num << max(0, -low) >= den << max(0, low), ("lower", x, low))
    check(num << max(0, -high) <= den << max(0, high), ("upper", x, high))


def certify():
    log_box(F(3), 207744, 207745)
    log_box(CSP, 58769, 58770)
    log_box(MOMENT, -58862, -58861)
    log_box(BASE, 52535, 52536)
    a, b, l, h = 207745, SCALE, 58770, -58861
    g = a - 4 * 58769
    upper = (
        (a, b, 0, l, l + F(g, 10), F(g, 10), F(g, 40), 0),
        (
            a,
            b,
            F(a, 3) + F(58862, 8),
            0,
            F(a, 6),
            F(a, 6) + F(h, 16),
            0,
            F(a, 3) + F(h, 4),
        ),
        (a, b, b + F(58862, 8), 0, 0, F(h, 16), F(a, 6), a - 2 * b + F(h, 4)),
    )
    check(tuple(tuple(map(ceil, row)) for row in upper) == ROWS, "upper matrix")
    check(min(*XI, *ETA) >= 0 and sum(ETA) == DEN, "dual weights")
    for j in range(8):
        left = sum(w * row[j] for w, row in zip(ETA, ROWS))
        right = Z * (j < 5) + sum(w * row[j] for w, row in zip(XI, STRUCTURE))
        check(left == right, ("dual column", j, left, right))
    check(Z < DEN * 52535 and BASE < F("1.3204"), "base margin")
    check(2 / CSP**4 + 2 / CSP**5 <= 1 and 3 / CSP**4 < 1, "CSP factor")
    for drops in [(1,), (3, 4), (5, 6, 7, 8)]:
        check(sum(BASE**-d for d in drops) <= 1, ("preprocessing", drops))
    check(BASE**-7 / (1 - 1 / BASE) <= 1, "long cycle tail")
    print(
        f"LP: 8/8 exact column identities; objective {Z}/{DEN} < 52535 in scaled units."
    )
    print(
        f"Base {BASE}; margin {F('1.3204') - BASE}. Graph branch budgets and CSP factor PASS."
    )


def natural_log_box(x, n=34):
    """Atanh series with its geometric tail, including negative arguments."""
    y = (x - 1) / (x + 1)
    total = 2 * sum(y ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    err = 2 * abs(y) ** (2 * n + 1) / ((2 * n + 1) * (1 - y * y))
    return total - err, total + err


def original_active_face(a0, a1, b0, b1, l0, l1):
    """Validate signs of the exact dual of an optimal basis of the old LP.
    Use an exact rational inverse and a norm bound for the transcendental
    coefficient perturbation. No numerical linear algebra is trusted."""
    precision = 10**12
    mid = [
        F(((lo + hi) * precision // 2), precision)
        for lo, hi in ((a0, a1), (b0, b1), (l0, l1))
    ]
    check(
        all(
            abs(x - bound) < F(2, precision)
            for x, box in zip(mid, ((a0, a1), (b0, b1), (l0, l1)))
            for bound in box
        ),
        "coefficient enclosure",
    )
    a, b, v = mid
    g = a - 4 * v
    costs = (
        (a, b, 0, v, v + g / 10, g / 10, 19 * g / 660, 0),
        (a, b, a / 3, 0, a / 6, a / 6, 0, a / 3),
        (a, b, b, 0, 0, 0, a / 6, a - 2 * b),
    )
    active = (0, 1, 3, 4, 6)
    matrix = [
        [row[j] for row in costs] + [-STRUCTURE[i][j] for i in active] + [-int(j < 5)]
        for j in range(8)
    ]
    matrix.append([1, 1, 1, 0, 0, 0, 0, 0, 0])
    augmented = [
        [F(x) for x in row] + [F(i == j) for j in range(9)]
        for i, row in enumerate(matrix)
    ]
    for col in range(9):
        idx = next(i for i in range(col, 9) if augmented[i][col])
        augmented[col], augmented[idx] = augmented[idx], augmented[col]
        augmented[col] = [x / augmented[col][col] for x in augmented[col]]
        for i in range(9):
            if i != col:
                coef = augmented[i][col]
                augmented[i] = [
                    x - coef * y for x, y in zip(augmented[i], augmented[col])
                ]
    inverse = [row[9:] for row in augmented]
    approx = [row[-1] for row in inverse]  # RHS is (0,...,0,1)
    check(
        all(
            sum(matrix[i][k] * inverse[k][j] for k in range(9)) == int(i == j)
            for i, j in product(range(9), repeat=2)
        ),
        "old basis inverse",
    )
    # Every matrix entry is a linear combination with absolute coefficient
    # sum <= 5 of the three logarithms, or is an exact integer.
    contraction = max(sum(map(abs, row)) for row in inverse) * 9 * F(10, precision)
    check(
        contraction < 1
        and min(approx[:-1]) > contraction * max(map(abs, approx)) / (1 - contraction),
        "old active dual signs",
    )
    for p, sgn in [(F(246, 10000), -1), (F(248, 10000), 1)]:
        q = (1 - 37 * p) / 3
        r = 4 * p + 2 * q
        s = 8 * p
        t = 3 * s
        pack = F(17, 132) * (s + t)
        # CSP minus either width row; common internal factor cancels.
        coef = pack - r / 2 - (s + t) / 6 - F(1, 10**9)
        weight = s + t - 4 * pack
        check(q > 0 and 2 * r > s and weight > 0 and coef < 0, "old primal face")
        lo = weight * l0 + coef * a1
        hi = weight * l1 + coef * a0
        check(hi < 0 if sgn < 0 else lo > 0, "old active crossing")
    print("Old LP: positive optimal basis and all three tight time rows certified.")


def prior_lp():
    a0, a1 = natural_log_box(F(3))
    b0, b1 = natural_log_box(F(2))
    lower, upper = F("1.3644300"), F("1.3644302")
    check(lower**5 < 2 * lower + 2 and upper**5 > 2 * upper + 2, "old root bracket")
    l0, l1 = natural_log_box(lower)[0], natural_log_box(upper)[1]
    # Tight face has d=s=8p, t=3s, r=4p+2q, m=r/2 and c=d+t.
    p = F(24674, 10**6)
    q = (1 - 37 * p) / 3
    r = 4 * p + 2 * q
    s = 8 * p
    d = s
    t = 3 * s
    c = d + t
    m = r / 2
    x = (p, q, r, s, t, d, c, m)
    check(
        min(x) >= 0
        and sum(x[:5]) == 1
        and all(sum(u * v for u, v in zip(row, x)) <= 0 for row in STRUCTURE),
        "old primal",
    )
    pack = (d + t) / 10 + 19 * c / 660
    I = p * a0 + q * b0
    costs = (
        I + (s + t - 4 * pack) * l0 + pack * a0,
        I + (m + (d + t + 2 * r - 4 * m) / 6) * a0,
        I + (r - 2 * m) * b0 + (m + c / 6) * a0,
    )
    check(
        s + t - 4 * pack >= 0 and min(costs) > natural_log_box(F("1.32034"))[1],
        "old LP lower",
    )
    eta = tuple(F(i, 10**9) for i in (872081561, 108128455, 19789984))
    xi = tuple(
        F(i, 10**9) for i in (6293660, 207626932, 0, 1223624, 305899, 10, 16951940)
    )
    z = F("0.277893717")
    # The table needs a narrower root enclosure than the displayed decimal.
    for _ in range(40):
        mid = (lower + upper) / 2
        if mid**5 > 2 * mid + 2:
            upper = mid
        else:
            lower = mid
    l0, l1 = natural_log_box(lower)[0], natural_log_box(upper)[1]
    g = a1 - 4 * l0
    mat = (
        (a1, b1, 0, l1, l1 + g / 10, g / 10, 19 * g / 660, 0),
        (a1, b1, a1 / 3, 0, a1 / 6, a1 / 6, 0, a1 / 3),
        (a1, b1, b1, 0, 0, 0, a1 / 6, a1 - 2 * b0),
    )
    for j in range(8):
        check(
            sum(w * row[j] for w, row in zip(eta, mat))
            <= z * (j < 5) + sum(w * row[j] for w, row in zip(xi, STRUCTURE)),
            ("old dual", j),
        )
    check(
        sum(eta) == 1
        and z + (eta[1] + eta[2]) * a1 / 10**9 < natural_log_box(F("1.32035"))[0],
        "old LP upper",
    )
    original_active_face(a0, a1, b0, b1, l0, l1)
    print("Old deterministic LP: 1.32034 < exp(optimum) < 1.32035 (exact primal/dual).")


def projection_tests():
    # All pairs of incidence relations between a binary x and two ternary
    # variables. Each of the two x-values may be blocked by either neighbor.
    total = 0
    for first, second in product(range(64), repeat=2):
        for a, b in product(range(3), repeat=2):
            chosen = (1 << a) | (1 << (3 + b))
            extends = any((mask & chosen) == 0 for mask in (first, second))
            forbidden = any(
                (first & (1 << i)) and (second & (1 << j))
                for i in (a, 3 + b)
                for j in (a, 3 + b)
            )
            check(extends == bool(not forbidden), "binary projection")
            total += 1
    return total


def cycle_tests():
    count = 0
    for k in range(3, 10):
        for outside in product(range(3), repeat=k):
            possible = {(a, a) for a in range(3) if a != outside[0]}
            for blocked in outside[1:]:
                possible = {
                    (a, x)
                    for a, b in possible
                    for x in range(3)
                    if x != b and x != blocked
                }
            extend = any(a != b for a, b in possible)
            first_diff = [
                j
                for j in range(1, k)
                if len(set(outside[:j])) == 1 and outside[j] != outside[0]
            ]
            check(extend == (k % 2 == 0 or len(first_diff) == 1), "cycle extension")
            count += 1
    return count


def rooted_edge_tests():
    # All multisets of <=5 matched leaf pairs on three independent star
    # parents and one precolored parent, respecting four leaves per star.
    # Includes loops (two siblings), parallel edges, and three-way dependence.
    types = list(combinations_with_replacement(range(4), 2))
    types.remove((3, 3))
    count = 0
    for k in range(6):
        for edges in combinations_with_replacement(types, k):
            if any(sum((u == v) + (w == v) for u, w in edges) > 4 for v in range(3)):
                continue
            total = 0
            for roots in product(range(3), repeat=3):
                col = roots + (0,)
                ways = 1
                for u, v in edges:
                    ways *= sum(
                        a != col[u] and b != col[v] and a != b
                        for a, b in product(range(3), repeat=2)
                    )
                total += ways
            check(F(total, 27 * 3**k) ** 4 <= MOMENT**k, "fourth moment product")
            count += 1
    return count


def neighbourhood(g, v):
    return {j for j in range(len(g)) if g[v] >> j & 1}


def distance_two(g, v):
    adjacent = neighbourhood(g, v)
    return {v} | adjacent | set().union(*(neighbourhood(g, w) for w in adjacent))


def palette_test():
    from itertools import permutations

    count = 0
    for colors in permutations(range(3)):
        for desired, actual in product(range(3), repeat=2):
            survives = all(
                i == desired or actual != color for i, color in enumerate(colors)
            )
            check(survives == (actual == colors[desired]), "palette forcing")
            count += 1
    return count


def root_caps():
    count = 0
    for ports in product(range(5), repeat=4):
        k = sum(p != 4 for p in ports)
        total = 0
        for i in range(3):
            w = 1
            for p in ports:
                w *= 1 if p == 4 else 2 if p in (3, i) else 3
            total += w
        cap = 2 * 3**k + 2**k
        check(
            total <= cap and cap**4 * 243**k <= 3 ** (4 * (1 + k)) * 178**k,
            ("root cap", ports),
        )
        count += 1
    return count


def greedy_forest(g, trees=None):
    """Greedy extension and both exchanges from Section 2. Trees store
    actual tree adjacency, separately from all the edges of g."""
    trees = [] if trees is None else trees
    kinds = set()

    def star(v, ns):
        return {v: set(ns), **{w: {v} for w in ns}}

    def attach(tree, v, fresh):
        tree[v].update(fresh)
        tree.update({w: {v} for w in fresh})

    while True:
        outside = set(range(len(g))).difference(*(t.keys() for t in trees))
        move = next(
            (
                (tree, v, neighbourhood(g, v) & outside)
                for tree in trees
                for v in tree
                if len(neighbourhood(g, v) & outside) >= (3 if len(tree[v]) == 1 else 1)
            ),
            None,
        )
        if move:
            tree, v, fresh = move
            kinds.add("promote" if len(tree[v]) == 1 else "attach")
            attach(tree, v, fresh)
            continue
        v = next(
            (v for v in sorted(outside) if len(neighbourhood(g, v) & outside) >= 4),
            None,
        )
        if v is not None:
            trees.append(star(v, neighbourhood(g, v) & outside))
            kinds.add("start")
            continue
        bad = next(
            (
                (tree, u, v)
                for tree in trees
                if len(tree) != 5
                for u in tree
                if len(tree[u]) == 1
                for v in neighbourhood(g, u) & outside
                if len(neighbourhood(g, v) & outside) == 3
            ),
            None,
        )
        if bad is None:
            return trees, kinds
        tree, u, v = bad
        (parent,) = tree[u]
        other = next((w for w in tree if w != parent and len(tree[w]) > 1), None)
        if other is None:
            tree[parent].remove(u)
            del tree[u]
            kinds.add("release leaf")
        else:
            replacement = star(other, tree[other])
            trees.remove(tree)
            trees.append(replacement)
            kinds.add("retain star")
        trees.append(star(v, (neighbourhood(g, v) & outside) | {u}))


def forest_audit(g, trees):
    R = {v for tree in trees for v in tree if len(tree[v]) == 1}
    I = {v for tree in trees for v in tree if len(tree[v]) > 1}
    H = set(range(len(g))) - R - I
    p = len(trees)
    q = len(I) - p
    r = len(R)
    S = {v for v in H if neighbourhood(g, v) & R}
    D = {v for v in S if len(neighbourhood(g, v) & H) == 3}
    T = H - S
    check(
        sum(len(tree) for tree in trees) == len(I) + r
        and all(len(tree[v]) == 1 or len(tree[v]) >= 4 for tree in trees for v in tree),
        "forest shape",
    )
    check(
        all(ns <= neighbourhood(g, v) for tree in trees for v, ns in tree.items()),
        "embedding",
    )
    check(
        all(len(neighbourhood(g, v) & H) <= 2 for v in R)
        and all(not neighbourhood(g, v) & H for v in I)
        and all(len(neighbourhood(g, v) & H) <= 3 for v in H),
        "maximality",
    )
    special = {v for tree in trees if len(tree) == 5 for v in tree if len(tree[v]) == 1}
    check(
        all(neighbourhood(g, v) & special for v in D)
        and not any(neighbourhood(g, v) & D for v in R - special),
        "normalization",
    )
    m_edges = []
    available = set(R)
    for u in sorted(R):
        if u in available and neighbourhood(g, u) & available:
            v = min(neighbourhood(g, u) & available)
            m_edges.append((u, v))
            available -= {u, v}
    d, s, t, m = len(D), len(S), len(T), len(m_edges)
    check(
        4 * p + 2 * q <= r and s <= 2 * r and d <= 8 * p and 2 * m <= r,
        "structural count",
    )
    eligible = sum(u in special or v in special for u, v in m_edges)
    check(d - 2 * r + 4 * m <= 4 * eligible, "matched-leaf charge")
    K = H | available
    check(
        sum(max(0, len(neighbourhood(g, v) & K) - 2) for v in K)
        <= d + t + 2 * (r - 2 * m),
        "remaining width measure (requires cubic T)",
    )


def forest_examples():
    # Start from valid embedded forests to force both normalization cases,
    # including a tree with >=2 internal vertices.
    def graph(n, edges):
        g = [0] * n
        for u, v in edges:
            g[u] |= 1 << v
            g[v] |= 1 << u
        return g

    def tree(edges):
        result = {}
        for u, v in edges:
            result.setdefault(u, set()).add(v)
            result.setdefault(v, set()).add(u)
        return result

    scenarios = [
        (
            10,
            [(0, i) for i in range(1, 6)],
            [(1, 6), (6, 7), (6, 8), (6, 9)],
            "release leaf",
        ),
        (
            12,
            [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7)],
            [(2, 8), (8, 9), (8, 10), (8, 11)],
            "retain star",
        ),
        (
            9,
            [(0, 1), (0, 2), (0, 3), (0, 4)],
            [(1, 5), (1, 6), (1, 7), (0, 8)],
            "promote",
        ),
    ]
    kinds = set()
    for n, edges, extra, tag in scenarios:
        g = graph(n, edges + extra)
        trees, covered = greedy_forest(g, [tree(edges)])
        forest_audit(g, trees)
        check(tag in covered, tag)
        kinds.update(covered)
    check("attach" in kinds, "internal extension")


def slot_matching(incident, caps):
    owner = {}

    def augment(i, seen):
        for j in incident[i]:
            for k in range(caps[j]):
                slot = (j, k)
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in owner or augment(owner[slot], seen):
                    owner[slot] = i
                    return True
        return False

    return all(augment(i, set()) for i in incident)


def terminal_matching_tests():
    """Every incidence graph of 3 variables and 3 components, for all
    capacity tuples in {1,3}^3. Compare augmenting paths to direct choices."""
    total = 0
    for bits in range(512):
        incident = [[j for j in range(3) if bits >> (3 * i + j) & 1] for i in range(3)]
        for caps in product((1, 3), repeat=3):
            direct = any(
                all(choice.count(j) <= caps[j] for j in range(3))
                for choice in product(*incident)
            )
            check(
                slot_matching(dict(enumerate(incident)), caps) == direct,
                "slot matching",
            )
            total += 1
    return total


def collision_audit():
    """Model the forced third child of a mixed nontriangle. Enumerate
    distinct-variable supports of the forced A and B literals. External
    ports that are hit are credited only once. Include contradictions and
    closed triples. Other unexposed edges can only help the charge."""
    total = 0
    types = set()
    for b, c in product((3, 4), repeat=2):
        # C0--B0, C0--A1, and A0--B0. Forbid A0 and take C0.
        # Thus A2 is forced, B0 is gone. A2 cannot see B0 or C0.
        for degree in (2, 3):
            for targets in combinations(
                (1, 2, 3, 4), degree
            ):  # variable ids B,C,out,out
                for vals in product(
                    *(
                        range(1, b) if v == 1 else range(1, c) if v == 2 else (0,)
                        for v in targets
                    )
                ):
                    links = list(zip(targets, vals))
                    if b == 3 and 1 in targets:
                        lost = next(v for t, v in links if t == 1)
                        remaining = 3 - lost
                        # Neighbors of forced B_remaining. These can hit
                        # fixed choices, alternatives, or fresh variables.
                        choices = [
                            [(v, k) for k in range(3 if v == 0 else c)]
                            if v < 3
                            else [(v, 0)]
                            for v in (0, 2, 3, 4)
                        ]

                        possibilities = chain.from_iterable(
                            product(*(choices[i] for i in indices))
                            for length in (2, 3)
                            for indices in combinations(range(4), length)
                        )
                    else:
                        remaining = None
                        possibilities = [()]
                    for more in possibilities:
                        # Independently execute the actual domain restrictions.
                        domains = [set(range(k)) for k in (3, b, c, 4, 4)]
                        domains[0] &= {2}
                        domains[2] &= {0}
                        domains[1].discard(0)
                        for v, k in links:
                            domains[v].discard(k)
                        if remaining is not None:
                            check(domains[1] == {remaining}, "forced B")
                            for v, k in more:
                                domains[v].discard(k)
                        measure = lambda n: {3: 21, 4: 40}.get(n, 0)
                        loss = sum(
                            measure(k) - measure(len(dom))
                            for k, dom in zip((3, b, c, 4, 4), domains)
                        )
                        lower = 21 + measure(c) + (21 if b == 3 else 19) + 19
                        if not all(domains):
                            types.add("contradiction")
                        elif loss >= lower:
                            types.add("charged")
                        else:
                            check(
                                b == 3
                                and remaining is not None
                                and all(t <= 2 for t, k in links + list(more)),
                                ("unaccounted mixed branch", b, c, links, more),
                            )
                            types.add("free tuple")
                        total += 1
    check(len(types) == 3, "mixed exceptional alternatives")
    return total


def induced_parts(vertices, adj):
    pending = set(vertices)
    parts = []
    while pending:
        root = min(pending)
        part = {root}
        stack = [root]
        while stack:
            new = (adj[stack.pop()] & pending) - part
            stack.extend(new)
            part.update(new)
        pending -= part
        parts.append(part)
    return parts


def packed_centers(adj, H):
    cubic = {v for v in H if len(adj[v] & H) == 3}
    components = sorted(induced_parts(H, adj), key=lambda part: -len(part & cubic))
    centers = set()
    for i, part in enumerate(components):
        candidates = part & cubic
        if not candidates:
            continue
        if i:
            while candidates:
                v = min(candidates)
                centers.add(v)
                candidates -= (
                    {v}
                    | (adj[v] & part)
                    | set().union(*(adj[u] & part for u in adj[v] & part))
                )
            continue
        compressed = {v: set() for v in candidates}
        for v in candidates:
            for u in adj[v] & part:
                prev, curr = v, u
                while len(adj[curr] & part) == 2:
                    (nxt,) = (adj[curr] & part) - {prev}
                    prev, curr = curr, nxt
                if curr in candidates and curr != v:
                    compressed[v].add(curr)
        reached = set()
        while reached != candidates:
            available = candidates - reached
            v = (
                min(available)
                if not reached
                else next(x for x in sorted(available) if compressed[x] & reached)
            )
            centers.add(v)
            reached |= (
                {v}
                | compressed[v]
                | set().union(*(compressed[y] for y in compressed[v]))
            )
    neighborhoods = [{v} | (adj[v] & H) for v in centers]
    check(len(set().union(*neighborhoods)) == 4 * len(centers), "disjoint centers")
    largest = max((len(part & cubic) for part in components), default=0)
    check(40 * len(centers) + 10 >= 4 * len(cubic) + largest, "packed center charge")
    return centers


def terminal_routes(g, trees):
    adj = [neighbourhood(g, v) for v in range(len(g))]
    verts = set(range(len(g)))
    I = {v for tree in trees for v in tree if len(tree[v]) > 1}
    R = {v for tree in trees for v in tree if len(tree[v]) == 1}
    H = verts - I - R
    centers = packed_centers(adj, H)
    U = set(R)
    M = set()
    for u in sorted(R):
        if u in U and adj[u] & U:
            v = min(adj[u] & U)
            M.update((u, v))
            U -= {u, v}

    def assigns(vertices, fixed):
        order = sorted(vertices)

        def visit(i):
            if i == len(order):
                yield dict(fixed)
            else:
                v = order[i]
                for col in range(3):
                    if all(fixed.get(u) != col for u in adj[v]):
                        fixed[v] = col
                        yield from visit(i + 1)
                        del fixed[v]

        yield from visit(0)

    def choices(v, fixed):
        return set(range(3)) - {fixed[u] for u in adj[v] if u in fixed}

    def dp(vertices, fixed):
        order = sorted(vertices)
        states = {()}
        bag = []
        for i, v in enumerate(order):
            here = bag + [v]
            future = set(order[i + 1 :])
            keep = [j for j, u in enumerate(here) if adj[u] & future]
            states = {
                tuple((state + (col,))[j] for j in keep)
                for state in states
                for col in choices(v, fixed)
                if all(u not in adj[v] or c != col for u, c in zip(bag, state))
            }
            bag = [here[j] for j in keep]
        return bool(states)

    def solve_csp(csp):
        nxt = csp.successors()
        if isinstance(nxt, bool):
            return nxt
        return any(solve_csp(c) for c in nxt[1])

    def csp_part(initial):
        for fixed in assigns(centers, dict(initial)):
            rest = verts - set(fixed)
            domains = {v: {4 * v + c for c in choices(v, fixed)} for v in rest}
            conflicts = [
                (4 * u + c, 4 * v + c)
                for v in rest
                for u in adj[v] & rest
                if u < v
                for c in range(3)
            ]
            if solve_csp(BinaryCSP(domains, conflicts)):
                return True
        return False

    answers = [False] * 3
    for initial in assigns(I, {}):
        if not answers[0]:
            answers[0] = csp_part(initial)
        for fixed in assigns(M, dict(initial)):
            if not answers[1]:
                answers[1] = dp(H | U, fixed)
            if not answers[2]:
                answers[2] = any(
                    all(dp(part, full) for part in induced_parts(H, adj))
                    for full in assigns(U, dict(fixed))
                )
            if all(answers):
                break
        if all(answers):
            break
    check(answers[0] == answers[1] == answers[2], ("terminal routes", g, answers))
    return answers[0]


def graph_image(g, keep, representative):
    reps = sorted({representative.get(v, v) for v in keep})
    index = {v: i for i, v in enumerate(reps)}
    result = [0] * len(reps)
    for v in keep:
        for u in neighbourhood(g, v) & keep:
            a = index[representative.get(u, u)]
            b = index[representative.get(v, v)]
            if a == b:
                return None
            result[a] |= 1 << b
    return result, index


@cache
def integrated_graph(g):
    n = len(g)
    if not n:
        return True
    keep = set(range(n))
    for v in range(n):
        if g[v].bit_count() <= 2:
            smaller, _ = graph_image(g, keep - {v}, {})
            return integrated_graph(tuple(smaller))
    cubic = {v for v in keep if g[v].bit_count() == 3}
    cycle = None
    for k in range(3, len(cubic) + 1):
        for sub in combinations(sorted(cubic), k):
            part = set(sub)
            if all(len(neighbourhood(g, v) & part) == 2 for v in part):
                cycle = part
                break
        if cycle is not None:
            break
    if cycle is None:
        trees, _ = greedy_forest(g)
        return terminal_routes(g, trees)
    exterior = keep - cycle
    if len(cycle) % 2 == 0:
        smaller, _ = graph_image(g, exterior, {})
        return integrated_graph(tuple(smaller))
    boundary = sorted(set().union(*(neighbourhood(g, v) - cycle for v in cycle)))
    for j in range(1, len(boundary)):
        image = graph_image(g, exterior, {v: boundary[0] for v in boundary[:j]})
        if image is None:
            continue
        smaller, idx = image
        a, b = idx[boundary[0]], idx[boundary[j]]
        smaller[a] |= 1 << b
        smaller[b] |= 1 << a
        check(n - len(smaller) == len(cycle) + j - 1, "cycle contraction size")
        if integrated_graph(tuple(smaller)):
            return True
    return False


def larger_terminal_examples():
    count = 0
    # Two special trees joined by a leaf matching, six residual vertices,
    # and up to two T vertices. Both equal/different parent cases can occur.
    for residual in (
        [(i, j) for i in range(10, 13) for j in range(13, 16)],
        [
            (10, 11),
            (11, 12),
            (12, 10),
            (13, 14),
            (14, 15),
            (15, 13),
            (10, 13),
            (11, 14),
            (12, 15),
        ],
    ):
        for exposed in (4, 5, 6):
            for obstruct in (False, True):
                g = [0] * 16
                leaves = (1, 2, 3, 4, 6, 7, 8, 9)
                edges = (
                    residual
                    + [(0, i) for i in leaves[:4]]
                    + [(5, i) for i in leaves[4:]]
                )
                edges += list(zip(leaves[:4], leaves[4:])) + [
                    (v, 10 + j % exposed) for j, v in enumerate(leaves)
                ]
                if obstruct:
                    edges += list(combinations(leaves[:4], 2))
                for u, v in edges:
                    g[u] |= 1 << v
                    g[v] |= 1 << u
                trees = [
                    {root: set(ls), **{v: {root} for v in ls}}
                    for root, ls in [(0, leaves[:4]), (5, leaves[4:])]
                ]
                forest_audit(g, trees)
                answer = terminal_routes(g, trees)
                domains = {v: {4 * v + j for j in range(3)} for v in range(16)}
                problem = BinaryCSP(
                    domains,
                    [(4 * v + j, 4 * w + j) for v, w in edges for j in range(3)],
                )
                check(
                    answer == problem.brute() == integrated_graph(tuple(g)),
                    "two-star end-to-end",
                )
                count += 1
    return count


def brute_graph(g, vertices, lists):
    chosen = {}

    def visit(i):
        if i == len(vertices):
            return True
        v = vertices[i]
        for col in lists[v]:
            if all(col != c or not (g[v] >> u & 1) for u, c in chosen.items()):
                chosen[v] = col
                if visit(i + 1):
                    return True
                del chosen[v]
        return False

    return visit(0)


def small_graphs():
    count = 0
    packed = 0
    branches = 0
    dp_cases = 0
    witnesses = 0
    tags = set()
    for n in range(7):
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            g = [0] * n
            for i, (a, b) in enumerate(edges):
                if bits >> i & 1:
                    g[a] |= 1 << b
                    g[b] |= 1 << a
            count += 1
            trees, _ = greedy_forest(g)
            forest_audit(g, trees)

            vs = list(range(n))
            full = [range(3)] * n
            answer = brute_graph(g, vs, full)
            check(integrated_graph(tuple(g)) == answer, ("graph decision", g))
            for v in vs:
                if g[v].bit_count() <= 2:
                    check(
                        answer == brute_graph(g, [u for u in vs if u != v], full),
                        "low degree",
                    )
                    branches += 1
                if g[v].bit_count() == 3:
                    rest = [u for u in vs if u != v]
                    extended = False
                    for color in range(3):
                        lists = [
                            tuple(
                                i for i in range(3) if i != color or not (g[v] >> u & 1)
                            )
                            for u in vs
                        ]
                        check(
                            sum(len(lists[u]) == 2 for u in rest) == 3, "star measure"
                        )
                        extended |= brute_graph(g, rest, lists)
                    check(extended == answer, "star branch")
                    branches += 1
            if max((b.bit_count() for b in g), default=0) <= 3:
                # exact frontier DP on a deliberately arbitrary order and lists
                lists = [
                    tuple(k for k in range(3) if not ((bits + v * 3) >> (k + v) & 1))
                    for v in vs
                ]
                states = {()}
                old = []
                for v in vs:
                    bag = old + [v]
                    new = [u for u in bag if g[u] >> (v + 1)]
                    states = {
                        tuple((state + (color,))[bag.index(u)] for u in new)
                        for state in states
                        for color in lists[v]
                        if all(
                            color != c or not (g[v] >> u & 1)
                            for u, c in zip(old, state)
                        )
                    }
                    old = new
                check(bool(states) == brute_graph(g, vs, lists), "frontier DP")
                dp_cases += 1
                if n and all(b.bit_count() == 3 for b in g):
                    covered = distance_two(g, 0)
                    centers = [0]
                    while len(covered) < n:
                        v = next(
                            (
                                x
                                for x in vs
                                if x not in covered and neighbourhood(g, x) & covered
                            ),
                            None,
                        )
                        if v is None:
                            break
                        before = len(covered)
                        centers.append(v)
                        covered |= distance_two(g, v)
                        check(len(covered) <= before + 8, "distance-three increment")
                    check(len(covered) <= 8 * len(centers) + 2, "packing bound")
                    nw, found = cubic_witnesses(g)
                    witnesses += nw
                    tags.update(found)
                    packed += 1
    # Two diamonds coupled at their tips realize the isolated-edge subbranch.
    diamond = [0] * 8
    for u, v in [
        (0, 1),
        (0, 2),
        (1, 2),
        (1, 3),
        (2, 3),
        (4, 5),
        (4, 6),
        (5, 6),
        (5, 7),
        (6, 7),
        (0, 4),
        (3, 7),
    ]:
        diamond[u] |= 1 << v
        diamond[v] |= 1 << u
    nw, found = cubic_witnesses(diamond)
    witnesses += nw
    tags.update(found)
    check(tags == {"three", "path", "triangle", "diamond"}, "cubic branch coverage")
    print(f"Cubic CSP: {witnesses} witnesses; all four structural cases covered.")
    return count, branches, dp_cases, packed


class BinaryCSP:
    """Reference implementation for auditing the proof's reductions.
    A literal's high bits identify its variable; two low bits name its value."""

    def __init__(self, domains, edges):
        self.domains = {v: frozenset(vals) for v, vals in domains.items()}
        self.adj = {lit: set() for vals in self.domains.values() for lit in vals}
        for a, b in edges:
            if a in self.adj and b in self.adj and a >> 2 != b >> 2:
                self.adj[a].add(b)
                self.adj[b].add(a)

    def edges(self):
        return {(a, b) for a, ns in self.adj.items() for b in ns if a < b}

    def arity(self, lit):
        return len(self.domains[lit >> 2])

    def mass(self):
        return sum({3: 21, 4: 40}.get(len(s), 0) for s in self.domains.values())

    def brute(self):
        def visit(remaining, selected):
            if not remaining:
                return True
            vals, *rest = remaining
            return any(
                not self.adj[a] & selected and visit(rest, selected | {a}) for a in vals
            )

        return visit(sorted(self.domains.values(), key=len), set())

    def restrict(self, yes=(), no=()):
        ds = dict(self.domains)
        lost = set(no)
        for a in yes:
            ds[a >> 2] = ds[a >> 2] & {a}
            lost.update(self.adj[a])
        return BinaryCSP({v: ds[v] - lost for v in ds}, self.edges())

    def propagate(self):
        ds = {v: set(s) for v, s in self.domains.items()}
        while ds and min(map(len, ds.values())) == 1:
            v = next(i for i, s in ds.items() if len(s) == 1)
            (a,) = ds.pop(v)
            for b in self.adj[a]:
                if b >> 2 in ds:
                    ds[b >> 2].discard(b)
        return BinaryCSP(ds, self.edges())

    def project(self, v):
        a, b = self.domains[v]
        ds = {i: set(s) for i, s in self.domains.items() if i != v}
        edges = self.edges()
        for x, y in product(self.adj[a], self.adj[b]):
            if x == y:
                ds[x >> 2].discard(x)
            elif x >> 2 != y >> 2:
                edges.add((x, y))
        return BinaryCSP(ds, edges)

    def merge(self, a, b):
        check(
            self.adj[a] == {b}
            and self.adj[b] == {a}
            and self.arity(a) == self.arity(b) == 3,
            "isolated merge precondition",
        )
        ds = dict(self.domains)
        alternatives = sorted(ds.pop(a >> 2) - {a}) + sorted(ds.pop(b >> 2) - {b})
        v = max(self.domains) + 1
        edges = self.edges()
        ds[v] = set(range(4 * v, 4 * v + 4))
        for j, x in enumerate(alternatives):
            edges.update(
                (4 * v + j, y) for y in self.adj[x] if y >> 2 in ds and y >> 2 != v
            )
        return BinaryCSP(ds, edges)

    def local_tuple(self):
        for k in range(1, min(3, len(self.domains)) + 1):
            for vs in combinations(self.domains, k):
                eligible = [
                    [
                        a
                        for a in self.domains[v]
                        if all(b >> 2 in vs for b in self.adj[a])
                    ]
                    for v in vs
                ]
                for xs in product(*eligible):
                    if not any(self.adj[a].intersection(xs) for a in xs):
                        return xs
        return None

    def successors(self):
        """Return a name and child instances, or a terminal Boolean."""
        if any(not s for s in self.domains.values()):
            return False
        if not self.domains:
            return True
        if any(len(s) == 1 for s in self.domains.values()):
            return "unit", [self.propagate()]
        for v, vals in self.domains.items():
            if len(vals) == 2:
                return "project", [self.project(v)]
        adj = self.adj
        W = lambda a: {3: 21, 4: 40}[self.arity(a)]
        loss = lambda a: {3: 21, 4: 19}[self.arity(a)]

        def child(drop, yes=(), no=(), merge=None):
            c = self.restrict(yes, no)
            if merge:
                c = c.merge(*merge)
            c = c.propagate()
            check(
                any(not s for s in c.domains.values())
                or self.mass() - c.mass() >= drop,
                ("actual CSP drop", drop, self.mass(), c.mass(), yes, no, merge),
            )
            return c

        def select(a, drop):
            return child(drop, yes=(a,))

        def exclude(a, drop):
            return child(drop, no=(a,))

        for a, ns in adj.items():
            if any(vals <= ns for vals in self.domains.values()):
                return "arc", [exclude(a, loss(a))]
            if any(b != a and adj[b] <= ns for b in self.domains[a >> 2]):
                return "dominate", [exclude(a, loss(a))]
        free = self.local_tuple()
        if free:
            return "free tuple", [child(19, yes=free)]
        for a, ns in adj.items():
            if len(ns) != 1:
                continue
            (b,) = ns
            if len(adj[b]) == 1:
                if self.arity(a) == self.arity(b) == 3:
                    return "isolated merge", [child(2, merge=(a, b))]
                return "isolated selection", [
                    select(a, W(a) + loss(b)),
                    select(b, W(b) + loss(a)),
                ]
            return "dangling", [
                select(b, W(b) + loss(a) + 19),
                child(loss(b) + W(a), (a,), (b,)),
            ]
        implications = {}
        multiple = None
        for a, ns in adj.items():
            for v, vals in self.domains.items():
                hit = ns & vals
                if len(hit) < 2:
                    continue
                multiple = (a, vals, hit)
                if len(vals - hit) == 1:
                    implications.setdefault(a, set()).update(vals - hit)
        if implications:
            for a, bs in implications.items():
                for b in bs:
                    if b not in implications:
                        return "implication target", [
                            select(b, W(b) + 38),
                            child(loss(b) + 19, no=(a, b)),
                        ]
            path = []
            a = next(iter(implications))
            while a not in path:
                path.append(a)
                a = min(implications[a])
            cyc = path[path.index(a) :]
            vs = {b >> 2 for b in cyc}
            if len(vs) != len(cyc) or any(adj[b].intersection(cyc) for b in cyc):
                return "inconsistent cycle", [exclude(a, loss(a))]
            if all(x >> 2 in vs for b in cyc for x in adj[b]):
                return "free cycle", [child(21, yes=cyc)]
            a, b = cyc[:2]
            return "implication cycle", [
                child(W(a) + W(b) + 19, yes=cyc),
                child(loss(a) + loss(b), no=cyc),
            ]
        if multiple:
            a, vals, hit = multiple
            return "split four", [child(59, no=(vals - hit) | {a}), child(40, no=hit)]
        for a, ns in adj.items():
            if len(ns) >= (3 if self.arity(a) == 4 else 4):
                return "high degree", [select(a, 97), exclude(a, loss(a))]
        mixed = [
            (a, b) for a in adj if len(adj[a]) == 3 for b in adj[a] if len(adj[b]) == 2
        ]
        if mixed:
            a, b = max(mixed, key=lambda ab: self.arity(ab[1]))
            (u,) = adj[b] - {a}
            if (
                u in adj[a]
                and self.arity(b) == 4
                and self.arity(u) == 3
                and len(adj[u]) == 2
            ):
                (x,) = adj[a] - {b, u}
                if self.arity(x) == 4:
                    b = x
                    (u,) = adj[b] - {a}
                    check(u not in adj[a], "mixed pivot change")
            if u not in adj[a]:
                ds = (
                    (78, 80, 80)
                    if self.arity(b) == 4
                    else ((84, 63, 82) if self.arity(u) == 3 else (84, 61, 101))
                )
                return "mixed path", [
                    select(a, ds[0]),
                    child(ds[1], (b,), (a, u)),
                    child(ds[2], (u,), (a,)),
                ]
            if self.arity(b) == 3 and len(adj[u]) == 2:
                return "mixed isolated", [
                    select(a, 84),
                    child(23, no=(a,), merge=(b, u)),
                ]
            if self.arity(b) == 3:
                drops = (84, 63, 84)
            elif self.arity(u) == 4:
                drops = (78, 80, 80)
            elif len(adj[u]) == 3:
                drops = (80, 82, 80)
            else:
                drops = (82, 82, 61)
            return "mixed triangle", [select(i, d) for i, d in zip((a, b, u), drops)]
        for vals in self.domains.values():
            if sum(len(adj[a]) == 3 for a in vals) >= 2:
                return "multi cubic", [
                    select(a, 84 if len(adj[a]) == 3 else 59) for a in vals
                ]
        components = []
        pending = set(adj)
        while pending:
            a = min(pending)
            component = {a}
            todo = [a]
            while todo:
                new = adj[todo.pop()] - component
                component.update(new)
                todo.extend(new)
            pending -= component
            if len(adj[a]) == 3:
                if len(component) == 4:
                    components.append((component, 1))
                    continue
                a, e = next(
                    (a, e)
                    for a, e in combinations(sorted(component), 2)
                    if e not in adj[a] and adj[a] & adj[e]
                )
                b = min(adj[a] & adj[e])
                (u,) = adj[b] - {a, e}
                if adj[a] == adj[e]:
                    return "three common", [child(105, (a, e)), exclude(e, 21)]
                if u not in adj[a]:
                    return "cubic path", [
                        select(e, 84),
                        child(105, (a,), (e,)),
                        child(84, (b,), (a, e, u)),
                        child(105, (u,), (a, e)),
                    ]
                if u not in adj[e]:
                    return "cubic triangle", [
                        select(e, 84),
                        child(105, (a,), (e,)),
                        child(84, (b,), (e,)),
                        child(105, (u,), (e,)),
                    ]
                (d,) = adj[a] - {b, u}
                (x,) = adj[e] - {b, u}
                return "diamond", [
                    child(44, no=(a, e), merge=(b, u)),
                    child(126, (a, e)),
                    child(147, (a, x)),
                    child(147, (e, d)),
                ]
            if len(component) == 3:
                components.append((component, 1))
                continue
            cycle = [a, min(adj[a])]
            while True:
                (nxt,) = adj[cycle[-1]] - {cycle[-2]}
                if nxt == a:
                    break
                cycle.append(nxt)
            ring = cycle + cycle
            for i in range(len(cycle)):
                if ring[i] >> 2 == ring[i + 3] >> 2:
                    return "repeat", [select(ring[i + 1], 59), select(ring[i + 2], 59)]
            for i in range(len(cycle)):
                seq = ring[i : i + 5]
                if len({a >> 2 for a in seq}) != 5:
                    continue
                if self.arity(seq[-1]) == 4 and all(
                    self.arity(a) == 3 for a in seq[:-1]
                ):
                    seq.reverse()
                v, b, c, d, e = seq
                return "five values", [
                    select(b, W(b) + loss(v) + loss(c)),
                    select(c, W(c) + loss(b) + loss(d)),
                    child(W(v) + W(d) + loss(b) + loss(c) + loss(e), (v, d)),
                ]
            if len(cycle) == 4:
                return "opposites", [child(80, cycle[::2]), child(80, cycle[1::2])]
            if len(cycle) >= 12:
                return "periodic free", [child(21, [cycle[i] for i in (0, 2, 5, 7)])]
            check(len(cycle) == 8, "cycle exhaustiveness")
            components.append((component, 3))
        incident = {
            v: [i for i, (part, _) in enumerate(components) if part & vals]
            for v, vals in self.domains.items()
        }
        return slot_matching(incident, [cap for _, cap in components])


def audited_csp(instance, coverage):
    brute = instance.brute()
    result = instance.successors()
    if isinstance(result, bool):
        check(result == brute, "terminal CSP")
        return result
    name, children = result
    coverage.add(name)
    solved = [
        audited_csp(c, coverage) for c in children
    ]  # check rejected children, too
    check(any(solved) == brute, ("CSP reduction", name))
    return any(solved)


def planted_csp_tests(coverage):
    """Plant each structural configuration before filling the unused literal
    slots with a cycle. Try deterministic permutations to expose the case at
    the top level as well as after propagation. Check every generated child."""
    from random import Random

    rng = Random(178243)
    count = 0

    def exercise(sizes, edges, closed):
        nonlocal count
        ds = {v: set(range(4 * v, 4 * v + k)) for v, k in enumerate(sizes)}
        spare = sorted(set.union(*ds.values()) - set(closed))
        for _ in range(10):
            for attempt in range(500):
                rng.shuffle(spare)
                if not spare or all(
                    spare[i] >> 2 != spare[(i + j) % len(spare)] >> 2
                    for i in range(len(spare))
                    for j in (1, 2)
                ):
                    break
            else:
                continue
            padding = [(a, spare[(i + 1) % len(spare)]) for i, a in enumerate(spare)]
            audited_csp(BinaryCSP(ds, edges + padding), coverage)
            count += 1

    def marked_graph(sizes, edges):
        exercise(sizes, [(4 * u, 4 * v) for u, v in edges], range(0, 4 * len(sizes), 4))

    marked_graph([3] * 5, list(combinations(range(5), 2)))  # high degree
    marked_graph([3] * 6, [(i, j) for i in range(3) for j in range(3, 6)])
    prism = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    marked_graph([3] * 6, prism)
    diamond = [
        (0, 1),
        (0, 2),
        (1, 2),
        (1, 3),
        (2, 3),
        (4, 5),
        (4, 6),
        (5, 6),
        (5, 7),
        (6, 7),
        (0, 4),
        (3, 7),
    ]
    # Rename the tips so the first distance-two witness is the twin pair.
    relabel = [0, 2, 3, 1, 4, 5, 6, 7]
    marked_graph([3] * 8, [(relabel[u], relabel[v]) for u, v in diamond])
    marked_graph(
        [3] * 8,
        [(u, u ^ (1 << k)) for u in range(8) for k in range(3) if u < u ^ (1 << k)],
    )
    triangles = prism[:6] + [(0, 3)]
    for b in (3, 4):
        sizes = [3] * 6
        sizes[1] = b
        marked_graph(sizes, triangles)
    bridge = [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 3), (0, 6), (6, 3)]
    marked_graph([3, 4, 3, 3, 3, 3, 4], bridge)
    marked_graph([3] * 5, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (0, 4), (3, 4)])
    # A mix of clique constraints and a pure two-component.
    twice = [
        (4 * i + j, 4 * k + j) for j in (0, 1) for i, k in combinations(range(4), 2)
    ]
    exercise([3] * 4, twice, [4 * i + j for i in range(4) for j in (0, 1)])
    for seq in (
        [0, 1, 2, 3],
        [0, 1, 2, 0, 3, 4],
        [0, 1, 2, 3, 4],
        list(range(4)) * 2,
        list(range(4)) * 3,
        list(range(4)) * 4,
    ):
        occ = [0] * max(4, 1 + max(seq))
        literals = []
        for v in seq:
            literals.append(4 * v + occ[v])
            occ[v] += 1
        # For a short cycle, padding its remaining colors with different
        # variables prevents an unrelated free tuple from masking the rule.
        sizes = [max(3, k) for k in occ]
        ring = list(zip(literals, literals[1:] + literals[:1]))
        exercise(sizes, ring, literals)
    # Pure implications are source-to-all-other-target-values. No outgoing
    # external edges are added to a free cycle.
    for k in (4, 5):
        raw = [(4 * v, 4 * ((v + 1) % k) + a) for v in range(k) for a in (1, 2)]
        for extra in ([], [(0, 4 * k)], [(0, 8)]):
            exercise([3] * (k + 2), raw + extra, [4 * v for v in range(k)])
    # Multiple adjacency to precisely half of a quaternary domain.
    exercise([3, 4, 3, 3, 3, 3], [(0, 4), (0, 5)], [0])
    # A five-cycle with high-degree alternatives. The only implications
    # left after simplification are its five intended arcs.
    ds = {v: set(range(4 * v, 4 * v + 3)) for v in range(10)}
    arcs = [(4 * i, 4 * ((i + 1) % 5) + j) for i in range(5) for j in (1, 2)]
    guards = [
        (4 * i + j, 4 * k + j)
        for i, k in combinations(range(10), 2)
        if k >= 5
        for j in (1, 2)
    ]
    guards += [(4 * i, 4 * k) for i, k in combinations(range(5, 10), 2)]
    for name, extra in [("free cycle", []), ("implication cycle", [(0, 20)])]:
        instance = BinaryCSP(ds, arcs + guards + extra)
        check(instance.successors()[0] == name, ("planted implication", name))
        audited_csp(instance, coverage)
        count += 1
    return count


def integrated_csp_tests():
    from random import Random

    coverage = set()
    count = 0
    # Every conflict graph on 3 two-valued variables (all 12 binary nogoods).
    ds = {v: set(range(4 * v, 4 * v + 2)) for v in range(3)}
    pairs = [(a, b) for i, j in combinations(ds, 2) for a, b in product(ds[i], ds[j])]
    for mask in range(1 << len(pairs)):
        audited_csp(
            BinaryCSP(ds, [e for i, e in enumerate(pairs) if mask >> i & 1]), coverage
        )
        count += 1
    # Reproducible larger ternary/quaternary adversaries supplement the
    # exhaustive local shape tests. Selection/exclusion is checked against
    # brute force at every node of each search, not just the root.
    rng = Random(52814000)
    for i in range(400):
        n = rng.randrange(4, 9)
        ds = {v: set(range(4 * v, 4 * v + rng.choice((3, 3, 4)))) for v in range(n)}
        pairs = [
            (a, b) for v, w in combinations(ds, 2) for a, b in product(ds[v], ds[w])
        ]
        edges = rng.sample(pairs, rng.randrange(len(pairs) // 10, len(pairs) // 3 + 1))
        audited_csp(BinaryCSP(ds, edges), coverage)
        count += 1
    count += planted_csp_tests(coverage)
    expected = {
        "unit",
        "project",
        "arc",
        "dominate",
        "free tuple",
        "isolated merge",
        "isolated selection",
        "dangling",
        "implication target",
        "inconsistent cycle",
        "free cycle",
        "implication cycle",
        "split four",
        "high degree",
        "mixed path",
        "mixed isolated",
        "mixed triangle",
        "multi cubic",
        "three common",
        "cubic path",
        "cubic triangle",
        "diamond",
        "repeat",
        "five values",
        "opposites",
        "periodic free",
    }
    check(
        coverage == expected,
        ("integrated coverage", expected - coverage, coverage - expected),
    )
    return count, coverage


def csp_vectors():
    """Build the measure table from the domain arities, including reversals."""
    weight, loss = (21, 40), (21, 19)
    vectors = []
    for a, b in product(range(2), repeat=2):
        if a or b:
            vectors.append((weight[a] + loss[b], weight[b] + loss[a]))
        vectors.append((weight[b] + loss[a] + 19, loss[b] + weight[a]))
        vectors.append((weight[a] + weight[b] + 19, loss[a] + loss[b]))
    for b in range(2):
        vectors.append((weight[b] + 38, loss[b] + 19))
    vectors.extend(
        (
            (40, 59),
            (19, 97),
            (21, 97),
            (78, 80, 80),
            (80, 82, 80),
            (61, 82, 82),
            (84, 63, 82),
            (84, 61, 101),
            (84, 63, 84),
            (84, 23),
            (84, 84, 59),
            (84, 105, 84, 105),
            (44, 126, 147, 147),
            (21, 105),
            (59, 59),
            (80, 80),
            (2,),
        )
    )
    for v, b, c, d, e in product(range(2), repeat=5):
        if e and not any((v, b, c, d)):
            continue  # reverse this path
        vectors.append(
            (
                weight[b] + loss[v] + loss[c],
                weight[c] + loss[b] + loss[d],
                weight[v] + weight[d] + loss[b] + loss[c] + loss[e],
            )
        )
    return sorted({tuple(sorted(v)) for v in vectors})


def check_csp_budgets():
    theta = F(25372737, 25000000)
    table = csp_vectors()
    check(theta**21 <= CSP, "scale conversion")
    check(
        max(sum(theta**-j for j in row) for row in table) < F(99997, 100000),
        "CSP uniform slack",
    )
    for vec in table:
        check(sum(theta**-j for j in vec) <= 1, ("CSP budget", vec))
    check(sum(CSP**-j for j in (1, 6, 7)) > 1, "discarded source recurrence")
    check(
        408 * (2 * 289**5000 - 3 * 288**5000) * 1000 > 941 * 433 * 2 * 289**5000
        and 8 * 941**3 > 6 * 941 * 1000**2 + 1000**3,
        "cut sweep",
    )
    print(
        f"CSP: all {len(table)} distinct branching budgets, measure scaling, cut constants PASS."
    )


def two_variable_tests():
    """Each possible 3x3 conflict matrix, every exterior unary restriction.
    Test selection, exclusion, logical implication, domination, free tuples,
    arc bans and empty/singleton domains against explicit projection."""
    count = 0
    options = range(3)
    for forbidden in range(512):
        good = [
            (x, y)
            for x, y in product(options, repeat=2)
            if not forbidden >> (3 * x + y) & 1
        ]
        support = [{y for x, y in good if x == a} for a in options]
        for left, right in product(range(8), repeat=2):
            allowed = {(x, y) for x, y in good if left >> x & 1 and right >> y & 1}
            sat = bool(allowed)
            for x in options:
                inc = {s for s in allowed if s[0] == x}
                exc = allowed - inc
                check(bool(inc or exc) == sat, "literal split")
                if len(support[x]) == 1:
                    y = next(iter(support[x]))
                    check(all(a != x or b == y for a, b in allowed), "implication")
                if not support[x]:
                    check(not inc, "arc ban")
                for x2 in options:
                    if x2 != x and left >> x2 & 1 and support[x] <= support[x2]:
                        check(bool(exc) == sat, "domination")
            count += 1
    return count


def normalized_branches(n, edges, closed, branches, extra_edges=()):
    """Every satisfying local assignment must extend to a permitted branch
    by changing only to closed literals. Open literals may have arbitrary
    additional conflicts outside the gadget. Each variable here has one
    marked literal; an unset bit denotes its original alternative."""

    def ok(mask):
        return all(
            mask & ((1 << a) | (1 << b)) != ((1 << a) | (1 << b))
            for a, b in edges + extra_edges
        )

    solutions = [x for x in range(1 << n) if ok(x)]
    good = [
        y
        for y in solutions
        if any(
            all(y >> a & 1 for a in yes) and all(not (y >> b & 1) for b in no)
            for yes, no in branches
        )
    ]
    closed_bits = sum(1 << i for i in closed)
    for x in solutions:
        check(
            any(x & y == x and (x ^ y) & ~closed_bits == 0 for y in good),
            ("uncovered CSP assignment", edges, branches, x),
        )
    return len(solutions)


def local_rule_tests():
    count = 0
    # A dangling literal can be recolored when its sole neighbor is absent.
    count += normalized_branches(3, ((0, 1), (1, 2)), (0,), (((1,), ()), ((0,), (1,))))
    # Six families of mixed arities share these exact semantic restrictions.
    for triangle in (False, True):
        edges = (
            ((0, 1), (1, 2), (0, 3), (0, 4))
            if not triangle
            else ((0, 1), (1, 2), (2, 0), (0, 3))
        )
        n = 5 if not triangle else 4
        branches = (
            (((0,), ()), ((1,), (0, 2)), ((2,), (0,)))
            if not triangle
            else (((0,), ()), ((1,), ()), ((2,), ()))
        )
        for extra in ((), ((2, 3),)) if not triangle else ((),):
            count += normalized_branches(n, edges, (1,), branches, extra)
    # Both ends special; every outside choice may be forbidden individually.
    for a, b in product((3, 4), repeat=2):
        for lm, rm in product(range(1 << (a - 1)), range(1 << (b - 1))):
            original = [
                (i, j)
                for i, j in product(range(a), range(b))
                if (i == 0 or lm >> (i - 1) & 1)
                and (j == 0 or rm >> (j - 1) & 1)
                and (i or j)
            ]
            merged = [(i, 0) for i in range(1, a) if lm >> (i - 1) & 1] + [
                (0, j) for j in range(1, b) if rm >> (j - 1) & 1
            ]
            check(bool(original) == bool(merged), "isolated tuple encoding")
            count += 1
    # Forcing an implication cycle or excluding it. Any exterior binary
    # restrictions may be imposed on the unselected alternatives.
    for k in range(2, 7):
        for mask in range(1 << k):
            implies = all(
                not (mask >> i & 1) or mask >> ((i + 1) % k) & 1 for i in range(k)
            )
            check(implies == (mask in (0, (1 << k) - 1)), "implication cycle")
            count += 1
    # A (4-valued) target hit twice: both halves of the domain accounted for.
    for hit in combinations(range(4), 2):
        for attacking, v in product((False, True), range(4)):
            valid = not (attacking and v in hit)
            check(
                valid == ((v in hit and not attacking) or v not in hit),
                "pair partition",
            )
            count += 1
    return count


def cubic_witnesses(g):
    n = len(g)
    ns = [neighbourhood(g, i) for i in range(n)]
    maxsets = [
        i
        for i in range(1 << n)
        if all(not (i >> v & 1) or not (i & g[v]) for v in range(n))
        and all(i >> v & 1 or i & g[v] for v in range(n))
    ]
    results = set()
    num = 0
    for a, e in product(range(n), repeat=2):
        if a == e or e in ns[a]:
            continue
        for b in ns[a] & ns[e]:
            (u,) = ns[b] - {a, e}
            if ns[a] <= ns[e]:
                tag = "three"
                branches = [({a, e}, set(), 5), (set(), {e}, 1)]
            elif u not in ns[a]:
                tag = "path"
                branches = [
                    ({e}, set(), 4),
                    ({a}, {e}, 5),
                    ({b}, {e, a, u}, 4),
                    ({u}, {e, a}, 5),
                ]
            elif u not in ns[e]:
                tag = "triangle"
                branches = [
                    ({e}, set(), 4),
                    ({a}, {e}, 5),
                    ({b}, {e}, 4),
                    ({u}, {e}, 5),
                ]
            else:
                tag = "diamond"
                (d,) = ns[a] - {b, u}
                (x,) = ns[e] - {b, u}
                branches = [
                    (set(), {a, e}, 2),
                    ({a, e}, set(), 6),
                    ({a, x}, set(), 7),
                    ({e, d}, set(), 7),
                ]
                check(
                    ns[b] - {a, e} == {u} and ns[u] - {a, e} == {b},
                    "diamond isolated merge",
                )
            results.add(tag)
            for yes, no, drop in branches:
                hit = set().union(no, yes, *(ns[z] for z in yes))
                check(len(hit) >= drop, ("cubic measure", tag, yes, no, hit))
            for mask in maxsets:
                check(
                    any(
                        all(mask >> v & 1 for v in yes)
                        and all(not (mask >> v & 1) for v in no)
                        for yes, no, _ in branches
                    ),
                    ("cubic cover", tag, mask),
                )
            num += 1
    return num, results


def cycle_literal_tests():
    """Independent transversals of every normalized cycle variable pattern
    through length eight, plus the long periodic boundary cases."""
    total = 0
    flags = set()

    def visit(seq, k):
        nonlocal total
        if len(seq) < k:
            for v in range(min(k, max(seq, default=-1) + 2)):
                if v not in seq[-2:] and seq.count(v) < 4:
                    visit(seq + [v], k)
            return
        if any(seq[i] in (seq[(i + 1) % k], seq[(i + 2) % k]) for i in range(k)):
            return
        masks = []
        for mask in range(1 << k):
            chosen = [seq[i] for i in range(k) if mask >> i & 1]
            if len(chosen) == len(set(chosen)) and not (
                mask & ((mask << 1) | (mask >> (k - 1)))
            ):
                masks.append(mask)
        cover = [
            m
            for m in masks
            if all(m | (1 << i) not in masks for i in range(k) if not (m >> i & 1))
        ]
        # Membership test for a covering branch uses maximal local selections.
        rotate = lambda i: [(i + j) % k for j in range(5)]
        if k == 3:
            flags.add("triangle")
            check(all(m.bit_count() == 1 for m in cover), "cycle clique")
        elif any(seq[i] == seq[(i + 3) % k] for i in range(k)):
            flags.add("repetition")
            i = next(i for i in range(k) if seq[i] == seq[(i + 3) % k])
            _, b, c, _, _ = rotate(i)
            # The two middle literals may replace another occurrence of the
            # same variable. A maximal *set of slots* would miss this switch.
            for m in masks:
                blocked = lambda mask, j: (
                    mask >> ((j - 1) % k) & 1 or mask >> ((j + 1) % k) & 1
                )
                check(
                    not blocked(m, b) or not blocked(m, c) or m >> b & 1 or m >> c & 1,
                    "cycle repetition",
                )
        elif any(len({seq[j] for j in rotate(i)}) == 5 for i in range(k)):
            flags.add("path")
            i = next(i for i in range(k) if len({seq[j] for j in rotate(i)}) == 5)
            v, b, c, d, _ = rotate(i)
            for m in masks:
                if not (m >> b & 1 or m >> c & 1):
                    if not (m >> v & 1):
                        j = b
                    elif not (m >> d & 1):
                        j = c
                    else:
                        continue
                    cleared = sum(1 << q for q in range(k) if seq[q] == seq[j])
                    check((m & ~cleared) | (1 << j) in masks, "cycle recoloring")
        else:
            flags.add("periodic" + str(k))
            used = {frozenset(seq[i] for i in range(k) if m >> i & 1) for m in masks}
            if k == 4:
                check(
                    used
                    == {
                        frozenset(z)
                        for pair in [(seq[0], seq[2]), (seq[1], seq[3])]
                        for t in range(3)
                        for z in combinations(pair, t)
                    },
                    "opposites",
                )
            else:
                cap = 3 if k == 8 else 4
                check(
                    used
                    == {
                        frozenset(z)
                        for t in range(cap + 1)
                        for z in combinations(range(4), t)
                    },
                    "component capacity",
                )
        total += 1

    for k in range(3, 9):
        visit([0], k)
    for k in (12, 16):
        visit(list(range(4)) * (k // 4), k)
    check(
        {
            "triangle",
            "repetition",
            "path",
            "periodic4",
            "periodic8",
            "periodic12",
            "periodic16",
        }
        <= flags,
        "cycle branch coverage",
    )
    return total


if __name__ == "__main__":
    certify()
    check_csp_budgets()
    print(
        f"Local CSP: {two_variable_tests()} two-variable domain/matrix instances, "
        f"{local_rule_tests()} branch and boundary checks, {cycle_literal_tests()} cycle patterns."
    )
    count, rules = integrated_csp_tests()
    print(
        f"Integrated CSP: {count} instances checked at every recursive node ({len(rules)} rule labels)."
    )
    print(f"Search witness: {palette_test()} palette extension checks.")
    forest_examples()
    print(
        f"625 root slot tuples: {root_caps()} passed; {terminal_matching_tests()} matching instances; "
        f"{collision_audit()} mixed-branch collision patterns."
    )
    prior_lp()
    print(f"Binary CSP projection: {projection_tests()} complete boundary assignments.")
    print(f"Cycle extension: {cycle_tests()} exterior color strings.")
    print(f"Matched-star counting: {rooted_edge_tests()} multigraph patterns.")
    print(f"All terminal routes: {larger_terminal_examples()} sixteen-vertex graphs.")
    graphs, branches, dp, packed = small_graphs()
    print(
        f"{graphs} labeled simple graphs through order 6; {branches} low-degree/star checks; "
        f"{dp} list-DP checks; {packed} cubic packing checks."
    )
