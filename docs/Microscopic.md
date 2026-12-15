# The microscopic law

The needed estimate is [`KS.Microscopic.Start`](../KSRefinement/OrbitStart.lean) for a compatible fixed coefficient array, on every sufficiently fine spacetime lattice. The comparison is multiplicative and may discard a constant independent of the field.

## Exchanging one link with a free copy

Write $K_t$ for the exact interacting kernel at physical time $t$ and $P_t$ for the kernel with the magnetic multiplier turned off. Fix a spatial link $e$. Primes indicate exchange of the $e$ coordinates of $U,W$ and of $V,X$ respectively. Lean proves

$$
K_t(U,V)P_t(W,X) \le
\exp\left(\frac{16t}{Ga^2}\right) K_t(U',V')P_t(W',X').
$$

The proof applies at every positive time and every positive spatial period. [BondExchange](../KSRefinement/BondExchange.lean) shows the potential cost using the two possible bases of a changed square and proves preservation of product Haar under the simultaneous exchange. [BondTransfer](../KSRefinement/BondTransfer.lean) integrates the inequality through kernel composition. [HeatExchange](../KSRefinement/HeatExchange.lean) uses the exact free product decomposition, the symmetric splitting and its uniform limit. No bound on the speed of convergence of that splitting is needed.

## A cutoff near the boundary of the chart

Let $U$ be the endpoint. Suppose $f,g$ are continuous nonnegative functions and $g(V)\le C f(V^{e\leftarrow W})$ whenever the cost of $U_e^{-1}W_e$ is at most $r$. Here $C\ge0$ and $V^{e\leftarrow W}$ replaces the single link. If $2Gt\le r$, then [`Family.collar`](../KSRefinement/HeatCollar.lean) gives

$$
\int K_t(U,V)g(V)\,dV\le
2C\exp\left(\frac{16t}{Ga^2}\right)\int K_t(U,V)f(V)\,dV .
$$

Use the free copy started at $U$. The function $1-q(U_e^{-1}W_e)/r$ has expectation at least one half by [the free first moment](../KSRefinement/FreeBond.lean). Multiply by it on the left. Wherever it is positive we may exchange the two copies and apply the assumed comparison. The resulting free integral is one. The price for this estimate is independent of the number of links.

This is a route to the logarithmic kernel bound in §2 using the heat semigroup. The estimate is useful when $g$ is supported where a cutoff varies and the cost of replacing a single bond provides an exponentially small $C$. Constructing the approximate density with the required differential estimates and identifying its physical Taylor coefficients remain open.
