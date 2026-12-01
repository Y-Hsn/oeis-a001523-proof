# Proof of the Conjecture $a(n) - a(n-1) = b(n-1)$

## Statement

For a positive integer $n$:
- Let $a(n)$ be the number of **weakly unimodal compositions** of $n$: ordered tuples of positive integers $(c_1, \dots, c_k)$ with $c_1 + \dots + c_k = n$ for which there exists an index $p \in \{1, \dots, k\}$ satisfying
  $$c_1 \le c_2 \le \dots \le c_p \ge c_{p+1} \ge \dots \ge c_k.$$
- Let $b(n)$ be the number of **alternating weakly decreasing compositions** of $n$: ordered tuples of positive integers $(q_1, \dots, q_k)$ with $q_1 + \dots + q_k = n$ such that
  $$q_i \ge q_{i+2} \quad \text{for all } 1 \le i \le k - 2.$$

**Theorem.** For every integer $n \ge 2$,
$$a(n) - a(n-1) = b(n-1).$$

---

## Setup and Notation

A **partition** of a nonnegative integer $s$ is a finite weakly decreasing tuple of positive integers $\pi = (\pi_1, \dots, \pi_r)$ with $\pi_1 \ge \dots \ge \pi_r \ge 1$ and $|\pi| := \pi_1 + \dots + \pi_r = s$. We write $\ell(\pi) := r$ for its **length** (number of parts) and $\max(\pi) := \pi_1$ for its **largest part**. For $s = 0$, the unique partition is the empty tuple $\emptyset = ()$, with $|\emptyset| = 0$, $\ell(\emptyset) = 0$, and $\max(\emptyset) = 0$.

For integers $m \ge 0$ and $d \in \mathbb{Z}$, define the finite set of ordered pairs of partitions
$$S_d(m) := \bigl\{ (\lambda, \mu) : \lambda, \mu \text{ are partitions},\; |\lambda| + |\mu| = m,\; \ell(\lambda) - \ell(\mu) = d \bigr\}.$$
Note that $S_d(m) = \emptyset$ whenever $|d| > m$, because $0 \le \ell(\lambda) \le |\lambda| \le m$ and $0 \le \ell(\mu) \le |\mu| \le m$.

The whole proof rests on translating **both** $a(n)$ and $b(n)$ into the same world of partition pairs $S_d(m)$.

---

## Lemma 1 (Unimodal compositions as partition pairs)

For every integer $n \ge 1$,
$$a(n) = \sum_{d \ge 1} |S_d(n)|.$$

### Proof

We compose two bijections.

**Step 1 (Split at the first peak).** We first biject weakly unimodal compositions of $n$ with pairs of partitions $(\alpha, \beta)$ satisfying $|\alpha| + |\beta| = n$ and $\max(\alpha) > \max(\beta)$.

- *Forward map:* Let $(c_1, \dots, c_k)$ be a weakly unimodal composition of $n \ge 1$. Let $M := \max_{1 \le i \le k} c_i \ge 1$, and let $m \in \{1, \dots, k\}$ be the **smallest** index such that $c_m = M$. By unimodality there is some peak index $p \in \{1, \dots, k\}$ with $c_1 \le \dots \le c_p \ge \dots \ge c_k$. Clearly $c_p = M$, so $m \le p$.
  - For $1 \le i < m$, we have $c_i \le c_{i+1}$ (since $i+1 \le p$) and $c_i < M$ (by minimality of $m$).
  - For $m \le i \le p$, we have $M = c_m \le c_i \le c_p = M$, so $c_i = M$; and for $p \le i < k$, $c_i \ge c_{i+1}$.

  Thus
  $$\alpha := (c_m, c_{m+1}, \dots, c_k), \qquad \beta := (c_{m-1}, c_{m-2}, \dots, c_1)$$
  are partitions (with $\beta = \emptyset$ if $m = 1$) such that $|\alpha| + |\beta| = n$, $\max(\alpha) = M \ge 1$, and $\max(\beta) \le M - 1 < \max(\alpha)$.

- *Inverse map:* Given partitions $\alpha = (\alpha_1, \dots, \alpha_r)$ and $\beta = (\beta_1, \dots, \beta_s)$ with $|\alpha| + |\beta| = n$ and $\max(\alpha) > \max(\beta)$, we must have $\max(\alpha) > \max(\beta) \ge 0$, so $r \ge 1$ and every part of $\beta$ is strictly less than $\alpha_1$. Reversing $\beta$ and concatenating with $\alpha$ produces
  $$(\beta_s, \beta_{s-1}, \dots, \beta_1, \alpha_1, \alpha_2, \dots, \alpha_r),$$
  a composition of $n$ that is weakly unimodal (with peak at $\alpha_1$) and whose **first** occurrence of its maximum $\alpha_1$ is precisely the entry $\alpha_1$.

These two maps are clearly mutual inverses.

**Step 2 (Conjugation).** For any nonempty partition $\pi = (\pi_1, \dots, \pi_r)$, its **conjugate** (the transpose of its Ferrers diagram) is the partition $\pi' = (\pi'_1, \dots, \pi'_{\pi_1})$ where $\pi'_j := \#\{i : \pi_i \ge j\}$ for $1 \le j \le \pi_1$; for the empty partition, set $\emptyset' := \emptyset$. Conjugation is an involution on partitions ($(\pi')' = \pi$) that preserves the sum ($|\pi'| = |\pi|$) and exchanges the largest part with the length ($\ell(\pi') = \max(\pi)$ and $\max(\pi') = \ell(\pi)$).

Applying conjugation to both entries, $(\alpha, \beta) \mapsto (\lambda, \mu) := (\alpha', \beta')$, gives a bijection between pairs $(\alpha, \beta)$ with $|\alpha| + |\beta| = n$, $\max(\alpha) > \max(\beta)$ and pairs $(\lambda, \mu)$ with $|\lambda| + |\mu| = n$, $\ell(\lambda) > \ell(\mu)$. The latter set is the disjoint union $\bigsqcup_{d \ge 1} S_d(n)$, so
$$a(n) = \sum_{d \ge 1} |S_d(n)|. \qquad \square$$

---

## Lemma 2 (Alternating weakly decreasing compositions as partition pairs)

For every integer $m \ge 1$,
$$b(m) = |S_0(m)| + |S_1(m)|.$$

### Proof

- *Forward map:* Given a composition $(q_1, \dots, q_k)$ of $m \ge 1$ with $q_i \ge q_{i+2}$ for all $1 \le i \le k - 2$, separate the odd-indexed and even-indexed parts:
  $$\lambda := (q_1, q_3, q_5, \dots), \qquad \mu := (q_2, q_4, q_6, \dots).$$
  Both $\lambda$ and $\mu$ are partitions (with $\mu = \emptyset$ when $k = 1$) satisfying $|\lambda| + |\mu| = m$.
  - If $k = 2r$ is even ($r \ge 1$), then $\ell(\lambda) = \ell(\mu) = r$, so $(\lambda, \mu) \in S_0(m)$.
  - If $k = 2r - 1$ is odd ($r \ge 1$), then $\ell(\lambda) = r$ and $\ell(\mu) = r - 1$, so $(\lambda, \mu) \in S_1(m)$.

- *Inverse map:* Given any $(\lambda, \mu) \in S_0(m) \sqcup S_1(m)$ with $m \ge 1$, let $r = \ell(\lambda)$ and $s = \ell(\mu)$, so $r - s \in \{0, 1\}$. We cannot have $r = 0$, because then $s = 0$ and $|\lambda| + |\mu| = 0 \ne m$. Thus $r \ge 1$, and interleaving $\lambda$ and $\mu$ gives
  $$(\lambda_1, \mu_1, \lambda_2, \mu_2, \dots, \lambda_r, \mu_r) \quad (\text{if } s = r) \qquad \text{or} \qquad (\lambda_1, \mu_1, \dots, \mu_{r-1}, \lambda_r) \quad (\text{if } s = r - 1),$$
  which is a nonempty composition of $m$ whose odd-indexed and even-indexed subsequences are $\lambda$ and $\mu$, hence weakly decreasing.

These two maps are mutual inverses, so $b(m) = |S_0(m)| + |S_1(m)|$. $\square$

---

## Proof of the Theorem

Fix an integer $n \ge 2$. Let
$$\mathcal{A}_m := \bigsqcup_{d \ge 1} S_d(m) = \bigl\{ (\lambda, \mu) : |\lambda| + |\mu| = m,\; \ell(\lambda) > \ell(\mu) \bigr\}.$$
By Lemma 1 and Lemma 2 (applied to $m = n - 1 \ge 1$), we have $|\mathcal{A}_n| = a(n)$, $|\mathcal{A}_{n-1}| = a(n-1)$, and $|S_0(n-1)| + |S_1(n-1)| = b(n-1)$. Thus we must prove
$$|\mathcal{A}_n| = |\mathcal{A}_{n-1}| + |S_0(n-1)| + |S_1(n-1)|.$$

Split $\mathcal{A}_n$ into two disjoint subsets according to whether $\lambda$ contains a part equal to $1$:
$$\mathcal{A}_n^{(1)} := \{ (\lambda, \mu) \in \mathcal{A}_n : 1 \in \lambda \}, \qquad \mathcal{A}_n^{(\ge 2)} := \{ (\lambda, \mu) \in \mathcal{A}_n : \text{every part of } \lambda \text{ is } \ge 2 \}.$$

### Bijection 1: $\mathcal{A}_n^{(1)} \longleftrightarrow S_0(n-1) \sqcup \mathcal{A}_{n-1}$

- *Forward map $\Phi_1$:* Given $(\lambda, \mu) \in \mathcal{A}_n^{(1)}$, since $\lambda$ is weakly decreasing and contains a $1$, its last part is $1$. Delete this last part $1$ from $\lambda$ to obtain $\tilde{\lambda}$, and set $\Phi_1(\lambda, \mu) := (\tilde{\lambda}, \mu)$.
  Then $|\tilde{\lambda}| + |\mu| = (|\lambda| - 1) + |\mu| = n - 1$, and $\ell(\tilde{\lambda}) - \ell(\mu) = (\ell(\lambda) - \ell(\mu)) - 1 \ge 0$.
  Hence $(\tilde{\lambda}, \mu) \in \bigsqcup_{d' \ge 0} S_{d'}(n-1) = S_0(n-1) \sqcup \mathcal{A}_{n-1}$.

- *Inverse map $\Psi_1$:* Given $(\tilde{\lambda}, \mu) \in S_0(n-1) \sqcup \mathcal{A}_{n-1}$, append a part equal to $1$ at the end of $\tilde{\lambda}$ to obtain $\lambda$. Since all parts of $\tilde{\lambda}$ are $\ge 1$, $\lambda$ is a valid partition containing at least one $1$, with $|\lambda| + |\mu| = (n - 1) + 1 = n$ and $\ell(\lambda) - \ell(\mu) = (\ell(\tilde{\lambda}) - \ell(\mu)) + 1 \ge 1$.
  Hence $(\lambda, \mu) \in \mathcal{A}_n^{(1)}$.

Clearly $\Psi_1 \circ \Phi_1 = \mathrm{id}$ and $\Phi_1 \circ \Psi_1 = \mathrm{id}$, so
$$|\mathcal{A}_n^{(1)}| = |S_0(n-1)| + |\mathcal{A}_{n-1}| = |S_0(n-1)| + a(n-1).$$

### Bijection 2: $\mathcal{A}_n^{(\ge 2)} \longleftrightarrow S_1(n-1)$

- *Forward map $\Phi_2$:* Given $(\lambda, \mu) \in \mathcal{A}_n^{(\ge 2)}$, set $d := \ell(\lambda) - \ell(\mu) \ge 1$. Define $\Phi_2(\lambda, \mu) := (\hat{\lambda}, \hat{\mu})$ by:
  1. **Subtract $1$ from every part of $\lambda$** to form $\hat{\lambda}$.
  2. **Add $1$ to every part of $\mu$**, and then **append $d - 1$ parts equal to $1$**, to form $\hat{\mu}$.

  Let us check that $(\hat{\lambda}, \hat{\mu}) \in S_1(n-1)$:
  - Because every part of $\lambda$ is $\ge 2$, $\hat{\lambda}$ is a valid partition with $\ell(\hat{\lambda}) = \ell(\lambda)$ and $|\hat{\lambda}| = |\lambda| - \ell(\lambda)$.
  - Adding $1$ to every part of $\mu$ produces $\ell(\mu)$ parts that are all $\ge 2$ and sum to $|\mu| + \ell(\mu)$ (if $\mu = \emptyset$, this produces $\emptyset$ with $0$ parts and sum $0$). Appending $d - 1 \ge 0$ ones yields a valid partition $\hat{\mu}$ with:
    - $\ell(\hat{\mu}) = \ell(\mu) + (d - 1) = \ell(\lambda) - 1$,
    - $|\hat{\mu}| = |\mu| + \ell(\mu) + (d - 1)$,
    - **exactly $d - 1$ parts equal to $1$** (since all shifted parts of $\mu$ are $\ge 2$).
  - Therefore $\ell(\hat{\lambda}) - \ell(\hat{\mu}) = \ell(\lambda) - (\ell(\lambda) - 1) = 1$, and
    $$|\hat{\lambda}| + |\hat{\mu}| = \bigl(|\lambda| - \ell(\lambda)\bigr) + \bigl(|\mu| + \ell(\mu) + d - 1\bigr) = n - \bigl(\ell(\lambda) - \ell(\mu)\bigr) + d - 1 = n - d + d - 1 = n - 1.$$
  Thus $(\hat{\lambda}, \hat{\mu}) \in S_1(n-1)$.

- *Inverse map $\Psi_2$:* Given $(\hat{\lambda}, \hat{\mu}) \in S_1(n-1)$, let $t \ge 0$ be the number of parts equal to $1$ in $\hat{\mu}$ (so $0 \le t \le \ell(\hat{\mu})$). Define $\Psi_2(\hat{\lambda}, \hat{\mu}) := (\lambda, \mu)$ by:
  1. **Add $1$ to every part of $\hat{\lambda}$** to form $\lambda$.
  2. **Delete all $t$ parts equal to $1$ from $\hat{\mu}$**, and **subtract $1$ from every remaining part of $\hat{\mu}$**, to form $\mu$.

  Let us check that $(\lambda, \mu) \in \mathcal{A}_n^{(\ge 2)}$:
  - Every part of $\lambda$ is $\ge 2$, $\ell(\lambda) = \ell(\hat{\lambda})$, and $|\lambda| = |\hat{\lambda}| + \ell(\hat{\lambda})$.
  - The $\ell(\hat{\mu}) - t$ parts of $\hat{\mu}$ that remain after deleting all ones are all $\ge 2$, so subtracting $1$ from each gives a valid partition $\mu$ (empty if $t = \ell(\hat{\mu})$) with $\ell(\mu) = \ell(\hat{\mu}) - t$ and
    $$|\mu| = (|\hat{\mu}| - t) - (\ell(\hat{\mu}) - t) = |\hat{\mu}| - \ell(\hat{\mu}).$$
  - Therefore $\ell(\lambda) - \ell(\mu) = \ell(\hat{\lambda}) - (\ell(\hat{\mu}) - t) = 1 + t \ge 1$, and
    $$|\lambda| + |\mu| = |\hat{\lambda}| + \ell(\hat{\lambda}) + |\hat{\mu}| - \ell(\hat{\mu}) = (n - 1) + \bigl(\ell(\hat{\lambda}) - \ell(\hat{\mu})\bigr) = (n - 1) + 1 = n.$$
  Thus $(\lambda, \mu) \in \mathcal{A}_n^{(\ge 2)}$.

- *Mutual inverses:*
  - Starting from $(\lambda, \mu) \in \mathcal{A}_n^{(\ge 2)}$ with $d = \ell(\lambda) - \ell(\mu)$, $\Phi_2(\lambda, \mu) = (\hat{\lambda}, \hat{\mu})$ has $t = d - 1$ ones in $\hat{\mu}$; applying $\Psi_2$ adds $1$ back to $\hat{\lambda}$ (giving $\lambda$) and deletes those $d - 1$ ones then subtracts $1$ from the remaining parts (giving $\mu$). Hence $\Psi_2 \circ \Phi_2 = \mathrm{id}$.
  - Starting from $(\hat{\lambda}, \hat{\mu}) \in S_1(n-1)$ with $t$ ones in $\hat{\mu}$, $\Psi_2(\hat{\lambda}, \hat{\mu}) = (\lambda, \mu)$ has $d = \ell(\lambda) - \ell(\mu) = 1 + t$; applying $\Phi_2$ subtracts $1$ from $\lambda$ (giving $\hat{\lambda}$) and adds $1$ to $\mu$ then appends $d - 1 = t$ ones (giving $\hat{\mu}$). Hence $\Phi_2 \circ \Psi_2 = \mathrm{id}$.

Therefore
$$|\mathcal{A}_n^{(\ge 2)}| = |S_1(n-1)|.$$

### Conclusion

Since $\mathcal{A}_n = \mathcal{A}_n^{(1)} \sqcup \mathcal{A}_n^{(\ge 2)}$,
$$a(n) = |\mathcal{A}_n| = |\mathcal{A}_n^{(1)}| + |\mathcal{A}_n^{(\ge 2)}| = a(n-1) + |S_0(n-1)| + |S_1(n-1)| = a(n-1) + b(n-1).$$
Subtracting $a(n-1)$ yields
$$a(n) - a(n-1) = b(n-1) \quad \text{for all } n \ge 2. \qquad \blacksquare$$

---

## Worked Example ($n = 4$)

For $n = 4$, $a(4) = 8$, $a(3) = 4$, and $b(3) = 4$. The full bijection maps the $8$ unimodal compositions of $4$ bijectively onto the $4$ unimodal compositions of $3$ plus the $4$ alternating weakly decreasing compositions of $3$:

| Unimodal of $4$ | Pair $(\lambda, \mu)$ | Case | Image |
| :--- | :--- | :--- | :--- |
| $(4)$ | $((1,1,1,1), \emptyset)$ | $1 \in \lambda,\; d=4$ | Unimodal $(3)$ |
| $(3,1)$ | $((2,1,1), \emptyset)$ | $1 \in \lambda,\; d=3$ | Unimodal $(2,1)$ |
| $(1,3)$ | $((1,1,1), (1))$ | $1 \in \lambda,\; d=2$ | Unimodal $(1,2)$ |
| $(2,1,1)$ | $((3,1), \emptyset)$ | $1 \in \lambda,\; d=2$ | Unimodal $(1,1,1)$ |
| $(1,2,1)$ | $((2,1), (1))$ | $1 \in \lambda,\; d=1$ | Alt-dec $(2,1)$ |
| $(1,1,2)$ | $((1,1), (2))$ | $1 \in \lambda,\; d=1$ | Alt-dec $(1,2)$ |
| $(1,1,1,1)$ | $((4), \emptyset)$ | $1 \notin \lambda,\; d=1$ | Alt-dec $(3)$ |
| $(2,2)$ | $((2,2), \emptyset)$ | $1 \notin \lambda,\; d=2$ | Alt-dec $(1,1,1)$ |

---

## Computational Checks (Supporting Evidence Only)

The proof above is completely general and does not rely on any computer check. As independent verification:
- `check_conjecture.py` computed $a(n)$ and $b(n)$ by brute-force enumeration of all compositions for $1 \le n \le 14$ and via generating functions up to $n = 150$, confirming $a(n) - a(n-1) = b(n-1)$ for all $2 \le n \le 150$ with zero mismatches.
- `verify_bijection.py` explicitly implemented Lemma 1, Lemma 2, $\Phi_1, \Psi_1, \Phi_2, \Psi_2$ and verified exhaustively that the forward and inverse maps are exact two-sided bijections on all compositions for every $2 \le n \le 15$ (up to $a(15) = 1765 = 1183 + 582$).
- `check_examples.py` generated and verified the worked tables for $n = 4$ and $n = 5$.
