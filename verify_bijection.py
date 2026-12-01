def compositions(n):
    if n == 0:
        yield ()
        return
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield (first,) + rest

def is_unimodal(c):
    if not c:
        return False
    m = max(c)
    idx = c.index(m)
    # Check non-decreasing up to idx and non-increasing from idx
    for i in range(idx):
        if c[i] > c[i + 1]:
            return False
    for i in range(idx, len(c) - 1):
        if c[i] < c[i + 1]:
            return False
    return True

def is_alt_decreasing(q):
    if not q:
        return False
    return all(q[i] >= q[i + 2] for i in range(len(q) - 2))

def conjugate(part):
    if not part:
        return ()
    m = part[0]
    return tuple(sum(1 for x in part if x >= j) for j in range(1, m + 1))

# Claim 1: Unimodal composition of n <-> partition pair (lam, mu) with len(lam) > len(mu)
def unimodal_to_pair(c):
    M = max(c)
    idx = c.index(M)
    alpha = c[idx:]              # weakly decreasing, max M
    beta = tuple(reversed(c[:idx]))  # weakly decreasing, parts <= M - 1
    return conjugate(alpha), conjugate(beta)

def pair_to_unimodal(lam, mu):
    assert len(lam) > len(mu)
    alpha = conjugate(lam)
    beta = conjugate(mu)
    return tuple(reversed(beta)) + alpha

# Claim 2: Alt-decreasing composition of m >= 1 <-> partition pair (lam, mu) with len(lam) - len(mu) in {0, 1}
def alt_to_pair(q):
    lam = q[0::2]
    mu = q[1::2]
    return lam, mu

def pair_to_alt(lam, mu):
    d = len(lam) - len(mu)
    assert d in (0, 1) and len(lam) >= 1
    out = []
    for i in range(len(mu)):
        out.append(lam[i])
        out.append(mu[i])
    if d == 1:
        out.append(lam[-1])
    return tuple(out)

# Main bijection:
# Input: c in U(n) (n >= 2)
# Output: ('U', c_prev) in U(n-1)  OR  ('B', q_prev) in D(n-1)
def forward_map(c):
    lam, mu = unimodal_to_pair(c)
    d = len(lam) - len(mu)
    assert d >= 1
    if 1 in lam:
        # Remove one 1 from lam (it is at the end since lam is weakly decreasing)
        assert lam[-1] == 1
        lam2 = lam[:-1]
        if d >= 2:
            # len(lam2) - len(mu) = d - 1 >= 1 -> U(n-1)
            return ('U', pair_to_unimodal(lam2, mu))
        else:
            # d == 1 -> len(lam2) - len(mu) = 0 -> even-length D(n-1)
            return ('B', pair_to_alt(lam2, mu))
    else:
        # Every part of lam is >= 2
        lam_hat = tuple(x - 1 for x in lam)
        mu_hat = tuple(x + 1 for x in mu) + (1,) * (d - 1)
        # len(lam_hat) - len(mu_hat) == 1 -> odd-length D(n-1)
        return ('B', pair_to_alt(lam_hat, mu_hat))

def inverse_map(tag, obj):
    if tag == 'U':
        lam2, mu = unimodal_to_pair(obj)
        # Insert a 1 at the end of lam2
        lam = lam2 + (1,)
        return pair_to_unimodal(lam, mu)
    elif tag == 'B':
        lam_in, mu_in = alt_to_pair(obj)
        diff = len(lam_in) - len(mu_in)
        if diff == 0:
            # Came from Subset 1 with d = 1
            lam = lam_in + (1,)
            return pair_to_unimodal(lam, mu_in)
        elif diff == 1:
            # Came from Subset 2
            t = sum(1 for x in mu_in if x == 1)
            lam = tuple(x + 1 for x in lam_in)
            mu = tuple(x - 1 for x in mu_in if x >= 2)
            assert len(lam) - len(mu) == 1 + t
            return pair_to_unimodal(lam, mu)
        else:
            raise ValueError("Invalid diff")
    else:
        raise ValueError("Invalid tag")

print("Exhaustive verification of the bijection for n = 2..15:")
for n in range(2, 16):
    U_n = [c for c in compositions(n) if is_unimodal(c)]
    U_prev = [c for c in compositions(n - 1) if is_unimodal(c)]
    D_prev = [q for q in compositions(n - 1) if is_alt_decreasing(q)]
    target_set = {('U', c) for c in U_prev} | {('B', q) for q in D_prev}

    mapped = set()
    for c in U_n:
        y = forward_map(c)
        assert y in target_set, f"Out of target: {c} -> {y}"
        assert y not in mapped, f"Collision: {c} -> {y}"
        mapped.add(y)
        c_back = inverse_map(*y)
        assert c_back == c, f"Inverse failed: {c} -> {y} -> {c_back}"

    assert mapped == target_set, f"Not surjective for n={n}"
    for tag, obj in target_set:
        c = inverse_map(tag, obj)
        assert is_unimodal(c) and sum(c) == n
        assert forward_map(c) == (tag, obj)

    print(f"  n={n:2d}: |U(n)|={len(U_n):4d} == |U(n-1)|({len(U_prev):4d}) + |D(n-1)|({len(D_prev):3d})  [bijection verified!]")

print("\nWorked example for n = 5 (showing only elements mapping to D(4)):")
U_5 = [c for c in compositions(5) if is_unimodal(c)]
for c in U_5:
    tag, obj = forward_map(c)
    if tag == 'B':
        lam, mu = unimodal_to_pair(c)
        print(f"  unimodal {c} -> pair ({lam}, {mu}) -> alt-dec {obj}")
