# (3,3,4,2) Bell polytope: the 159 facet classes are complete

**Claim.** N = 159. The local polytope of the bipartite scenario (X,Y,A,B) = (3,3,4,2) has exactly 159 classes of
facets up to relabelling of each party's settings and of the outcomes of each setting (no party exchange),
positivity included. This proves that the list of Jesus and Zambrini Cruzeiro (PRA 108, 052220, 2023) is complete.

`run.py` re-derives every facet class from scratch in exact arithmetic (about 2.5 minutes on one core, Python and
numpy only) and prints `{"interval": ["159", "159"]}`.

## Method: Bob's binary outcomes turn facets into small piecewise-linear patterns

Write a vertex as (f,g), with f in {0..3}^3 Alice's outputs and g in {0,1}^3 Bob's outputs, a vertex of the unit cube Q.

**Lemma 0 (representation).** Every affine function on the polytope can be written
I(f,g) = sum_x l_{x,f_x}(g), with 12 affine functions l_{x,a} on R^3 (one "piece" per Alice setting x and outcome a),
because p(ab|xy) = [f_x = a][g_y = b] and [g_y = b] is affine in g. Two such representations give the same function
exactly when they differ by a gauge: l_{x,a} -> l_{x,a} + c_x with c_x affine and c_1 + c_2 + c_3 = 0 (8 dimensions;
48 - 8 = 40 = 39 + 1).

**Lemma 1 (structure of a facet).** Let I >= 0 be a facet, psi_x(g) = min_a l_{x,a}(g), T the set of g with
sum_x psi_x(g) = 0 (the Bob strategies that occur in tight vertices), A_x(g) the minimising outcomes, and
M_{x,a} = {g in T : a in A_x(g)} (the "cell" of piece (x,a)). A vertex (f,g) is tight iff g is in T and f_x is in
A_x(g) for every x. The functionals vanishing on the tight set are the l' whose pieces agree on every cell up to
a common value phi_x(g), with sum_x phi_x = 0 on T. Map such l' to (phi_x): the kernel has dimension
sum_{x,a} (4 - affine rank of M_{x,a}), and the image is {(phi_x) : phi_x in Im_x, sum_x phi_x = 0}, where Im_x is the
space of functions on T that are affine on every cell of setting x. Since I is a facet, the whole space is
9-dimensional (the ray of I plus the gauge). Consequences:

- T has affine rank 4 (otherwise every cell has rank at most 3 and the kernel alone has dimension at least 12);
  then the gauge injects, so the kernel has dimension at most 1.
- Kernel of dimension 1: exactly one cell has rank 3 and I is, up to gauge, kappa(g)[f_x = a] with kappa affine,
  non-negative on Q and vanishing on 3 affinely independent cube vertices, so kappa is a facet of the cube: I is the
  positivity facet p(a,b|x,y) >= 0 (one class, 72 facets).
- Kernel 0: every cell has affine rank 4, |T| >= 5 (with |T| = 4 the solution space is the 8-dimensional gauge),
  and dim{(phi_x) in Im_1 x Im_2 x Im_3 : sum = 0} = 9, so modulo gauge there is a single ray, and
  (psi_x restricted to T) is that ray up to a positive or negative factor. Each piece l_{x,a} is the affine function
  equal to psi_x on its cell, and l_{x,a}(g) > psi_x(g) for g in T outside the cell.

So a non-positivity facet is fixed by T, by each setting's family of distinct cells (at most 4, covering T, each
of affine rank 4), by a sign, and by how Alice's 4 outcomes are distributed over the cells.

**Lemma 2 (pruning families).** Two cells M, N of one setting cannot contain the two sides of an affine circuit
(C+ in M, C- in N) unless both sides lie in M and N: if z = sum lambda_i m_i = sum mu_j n_j with a point of positive
weight outside the other cell, then l_N(z) > l_M(z) >= l_N(z). `run.py` computes the 20 circuits of the cube and
keeps every family of at most 4 cells that covers T and has no such pair (all families a facet can have, and more).

## What run.py does

1. For each of the 8 orbits of Bob-strategy sets T (|T| >= 5, affine rank 4) under Bob's 48 relabellings: list the
   cells, the circuit-compatible covering families of at most 4 cells (1,585 for T = Q), and group them by Im(F).
2. For every multiset of three spaces (settings are interchangeable) it checks the dimension of the sum-zero space
   (a rank modulo a prime is used only to discard triples, which is safe because it can only lower the rank), solves
   exactly for the ray, and for both signs keeps every family that realises it strictly, every distribution of the 4
   outcomes over the cells, and only those strictly positive at the cube vertices outside T. This yields 5,832
   candidate inequalities, which by Lemmas 0-2 include a relabelling of every facet other than positivity.
3. An embedded certificate (27 KB) gives, for each candidate, a class number and a relabelling; `run.py` applies it
   and checks that every candidate becomes exactly its class representative (158 classes).
4. With positivity, the 159 representatives are checked to be facets (non-negative on all 512 vertices; tight
   vertices of rank 39 modulo a prime, a lower bound on the true rank) and pairwise inequivalent by an invariant every
   relabelling preserves (multiset over vertices of the slack and of the sorted slacks of its neighbours that differ in
   one Alice output, or in one Bob output).

So N >= 159 (159 inequivalent facets) and N <= 159 (every facet is one of them): N = 159.

## Cross-checks (not part of run.py)

- Orbit sizes of the 158 non-positivity classes, from an exhaustive stabiliser count over the 3,981,312
  relabellings (a separate C program), add up to 23,973,192, plus 72 positivity facets: 23,973,264 facets in all,
  the total stated by Jesus and Zambrini Cruzeiro. The number of tight vertices per class ranges from 78 to 256
  (448 for positivity).
- The same method, run for the smaller scenarios (2,3,2,2), (3,3,2,2) and (2,3,3,2), reproduces exactly the full
  facet lists computed by lrs (48, 684 and 1,260 facets).

Only the class count is claimed: the representatives were not matched one by one against the published table.
