#!/usr/bin/env python3
"""
Zero-dependency independent verifier for R(4, 4, 6) 3-colorings in standard
McKay comma-separated graph6 format (as used by ramseygraphs.org).

Checks:
  1. Valid graph6 encoding with identical vertex count n across all 3 colors.
  2. Undirected, loopless graphs whose edge sets form an exact disjoint
     partition of the complete graph K_n (total edges = n*(n-1)/2).
  3. Exhaustive all-vertex clique search confirming:
       - Color 0 has 0 copies of K_4
       - Color 1 has 0 copies of K_4
       - Color 2 has 0 copies of K_6
"""
import hashlib
import sys
import time


def decode_g6(s: str):
    s = s.strip()
    vals = [ord(c) - 63 for c in s]
    if vals[0] < 63:
        n = vals[0]
        idx = 1
    elif vals[0] == 63:
        n = (vals[1] << 12) | (vals[2] << 6) | vals[3]
        idx = 4
    else:
        raise ValueError(f"Unsupported graph6 header byte: {vals[0]}")

    bits = []
    for x in vals[idx:]:
        for sh in range(5, -1, -1):
            bits.append((x >> sh) & 1)

    need = n * (n - 1) // 2
    if len(bits) < need:
        raise ValueError(f"Truncated graph6 payload: {len(bits)} < {need}")

    adj = [0] * n
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            pos += 1
    return n, adj


def count_cliques(adj, K: int) -> int:
    n = len(adj)

    def rec(cand: int, rem: int) -> int:
        if rem == 1:
            return cand.bit_count()
        if rem == 2:
            tot = 0
            while cand:
                lsb = cand & -cand
                u = lsb.bit_length() - 1
                cand ^= lsb
                tot += (cand & adj[u]).bit_count()
            return tot
        tot = 0
        while cand:
            lsb = cand & -cand
            u = lsb.bit_length() - 1
            cand ^= lsb
            nxt = cand & adj[u]
            if nxt.bit_count() >= rem - 1:
                tot += rec(nxt, rem - 1)
        return tot

    total = 0
    for v in range(n):
        m = (adj[v] >> (v + 1)) << (v + 1)
        if m.bit_count() >= K - 1:
            total += rec(m, K - 1)
    return total


def verify_file(path: str):
    t0 = time.time()
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    parts = [p.strip() for p in raw.decode("ascii").strip().split(",")]
    if len(parts) != 3:
        raise AssertionError(f"Expected 3 comma-separated graph6 strings, got {len(parts)}")

    decoded = [decode_g6(p) for p in parts]
    n = decoded[0][0]
    if not all(nn == n for nn, _ in decoded):
        raise AssertionError("Vertex counts differ across colors")

    full_mask = (1 << n) - 1
    adjs = [a for _, a in decoded]
    for v in range(n):
        m0, m1, m2 = adjs[0][v], adjs[1][v], adjs[2][v]
        if ((m0 | m1 | m2) >> v) & 1:
            raise AssertionError(f"Self-loop at vertex {v}")
        if (m0 & m1) or (m0 & m2) or (m1 & m2):
            raise AssertionError(f"Overlapping edge colors at vertex {v}")
        if (m0 | m1 | m2) != (full_mask ^ (1 << v)):
            raise AssertionError(f"Missing edge at vertex {v}")

    edges = [sum(m.bit_count() for m in a) // 2 for a in adjs]
    assert sum(edges) == n * (n - 1) // 2

    k4_0 = count_cliques(adjs[0], 4)
    k4_1 = count_cliques(adjs[1], 4)
    k6_2 = count_cliques(adjs[2], 6)
    degs = [(min(m.bit_count() for m in a), max(m.bit_count() for m in a)) for a in adjs]
    dt = time.time() - t0

    print(f"File: {path}")
    print(f"  SHA-256:       {sha}")
    print(f"  Order n:       {n}  (proves R(4, 4, 6) >= {n + 1})")
    print(f"  Edge counts:   {edges}  (sum = {sum(edges)} == C({n},2))")
    print(f"  Degree ranges: {degs}")
    print(f"  Cliques found: K4(c0)={k4_0}, K4(c1)={k4_1}, K6(c2)={k6_2}  [{dt:.2f}s]")

    if k4_0 != 0 or k4_1 != 0 or k6_2 != 0:
        raise AssertionError("VERIFICATION FAILED: forbidden monochromatic clique detected!")
    print(f"  STATUS:        PASS (R(4, 4, 6) >= {n + 1} verified)")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_r446_g6.py <file1.g6.txt> [file2.g6.txt ...]", file=sys.stderr)
        sys.exit(2)
    for p in sys.argv[1:]:
        verify_file(p)
