"""Exact finite checks for the fractional primitive-set manuscript.

No claim about the asymptotic constants is inferred from these checks.
"""


def primitive(values):
    ordered = sorted(values)
    return all(y % x for i, x in enumerate(ordered) for y in ordered[i + 1:])


def all_primitive(n):
    return [s for mask in range(1 << n)
            if primitive(s := tuple(i + 1 for i in range(n) if mask >> i & 1))]


def intervals(weights, denominator):
    """Maximum chain sum, all numerators in common units."""
    end = {0: 0}
    result = {}
    for i, w in enumerate(weights, 1):
        start = max((end[d] for d in range(1, i) if i % d == 0), default=0)
        end[i] = start + w
        assert 0 <= start <= end[i] <= denominator
        result[i] = (start, end[i])
    return result


def gap():
    cutoffs = (3, 5, 7, 9, 11, 13, 15)
    left = (4, 6, 7, 9, 10, 11, 13, 15)
    right = (2, 3, 5, 7, 11, 13)
    assert primitive(left) and primitive(right)
    w = [int(i in left) + int(i in right) for i in range(1, 16)]
    ends = intervals(w, 2)
    for i, x in enumerate(cutoffs, 1):
        assert sum(w[:x]) >= 2 * i
    for t in (0, 1):
        assert primitive([m for m, (a, b) in ends.items() if a <= t < b])
    candidates = all_primitive(15)
    assert not any(len(s) >= len(cutoffs) and
                   all(a <= b for a, b in zip(s, cutoffs)) for s in candidates)
    print('gap: fractional feasible, integral infeasible; primitive sets:', len(candidates))


def transport(weights):
    """Unit-copy bipartite matching, independent of min-cut enumeration."""
    items = [x for x, count in enumerate(weights, 1) for _ in range(count)]
    arcs = {x: [j for j, y in enumerate(items) if y > x and not y % x]
            for x in set(items)}
    matched = {}

    def augment(i, seen):
        for j in arcs[items[i]]:
            if j in seen:
                continue
            seen.add(j)
            if j not in matched or augment(matched[j], seen):
                matched[j] = i
                return True
        return False

    for i in range(len(items)):
        augment(i, set())
    return len(items) - len(matched)


def flow_check():
    n = 9
    families = all_primitive(n)
    for mask in range(1 << n):
        w = [(mask >> i).bit_count() for i in range(n)]
        opt = max(sum(w[i - 1] for i in s) for s in families)
        assert opt == transport(w)
    print('weighted transport vs all primitive subsets:', 1 << n)


def grid_check():
    # Work in units 1/256. Grid widths are 2, 1/8 and 1/16, and
    # (2/128)/(1/8) + ((1/8)/16)/(1/16) = 1/4.
    unit = 256
    counts = [1]
    tests = 0
    for width, length in ((512, 128), (32, 16), (16, 8)):
        mesh = width // length
        tally = [0] * (len(counts) + width)
        for x, c in enumerate(counts):
            for i in range(length):
                tally[x + i * mesh] += c
        counts = tally
        prefix = [0]
        for c in counts:
            prefix.append(prefix[-1] + c)
        for a in range(unit // 2, 3 * unit // 2):
            for b in range(a + 1, 3 * unit // 2 + 1):
                for offset in (0, 1):
                    hits = prefix[b + offset] - prefix[a + offset]
                    assert 4 * unit * hits >= prefix[-1] * max(0, b - a - mesh)
                    tests += 1
    print('grid bounds for half-open intervals:', tests)


def primes(bound):
    result = []
    for n in range(2, bound):
        if all(n % p for p in result if p * p <= n):
            result.append(n)
    return result


def merge_check():
    labels = primes(600)
    marker_set = set(labels)
    # Deliberately exercise overlapping families, powers and reused labels.
    families = [[1], [8, 12, 18, 27], [12, 18, 25], [6, 35, 49],
                [3 * 607, 5 * 607, 7 * 613], [607, 613, 617], [2, 3, 5]]
    table, outputs = {}, []
    for i, family in enumerate(families):
        assert primitive(family)
        for m in family:
            r = m
            for q in marker_set:
                while r % q == 0:
                    r //= q
            key = (i, m // r)
            table.setdefault(key, labels[len(table)])
            outputs.append(table[key] * r)
    assert len(outputs) == len(set(outputs)) and primitive(outputs)
    print('tagged elements in overlapping families:', len(outputs))


def shape_check():
    # Small model of (6): prefix in {1,2}, coarse marker, and two bins.
    # A maximal chain has three strict steps (four shapes).
    # Marker interval estimates are asymptotic and not tested here.
    markers = primes(400)[3:67]
    bins = (primes(600)[70:86], primes(600)[87:95])
    assert len(markers) == 64 and list(map(len, bins)) == [16, 8]
    outputs = []
    for prefix in (1, 2):
        for mask in range(4):
            start = (prefix - 1 + mask.bit_count()) * 64
            choices = [(1, 0)]
            for i, group in enumerate(bins):
                if mask >> i & 1:
                    choices = [(prod * p, delta + 2 * j) for prod, delta in choices
                               for j, p in enumerate(group)]
            hits = []
            for j, marker in enumerate(markers):
                for prod, delta in choices:
                    threshold = 384 - 8 * j - delta
                    if start <= threshold < start + 64:
                        hits.append(prefix * marker * prod)
            assert len(hits) * 32 >= len(markers) * len(choices)
            outputs.extend(hits)
    assert primitive(outputs)
    print('outputs in small threshold model:', len(outputs))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    gap()
    flow_check()
    grid_check()
    merge_check()
    shape_check()
