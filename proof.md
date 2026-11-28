# Deterministic 3-Coloring in O*(1.32025ⁿ)

**Theorem.** For a finite undirected graph on $n$ vertices, proper 3-colorability is decidable deterministically in $n^{O(1)}(5281/4000)^n$ time. Here $5281/4000=1.32025$. A proper coloring assigns one of three colors to each vertex and different colors to the endpoints of every edge. $O^*$ suppresses factors polynomial in the input size. Loops cause immediate rejection. Parallel edges may be coalesced. All asymptotic constants below are absolute, including the large constants used to construct a decomposition.

The improvement is in the enumeration of matched leaves. Their parents' colors determine their lists. Accounting for those colors reduces **both** decomposition costs. We use an elementary $1/8$ packing guarantee on a connected subcubic graph and give the bounded-width and CSP subroutines below. The latter two sections matter to the unconditional bound.

## 1. Preprocessing

Delete any vertex of degree at most two. Every coloring of its deletion extends by an unused color. Otherwise, look for a cycle in the subgraph induced by the degree-three vertices. Take a shortest such cycle, of length $k$. To find it in polynomial time, temporarily omit each edge in turn and use breadth-first search for a shortest path between its ends in the induced subgraph. Minimize the resulting cycle length. It has no chord. Write $w_i$ for the unique neighbor outside the cycle at its $i$th vertex. The $w_i$ can repeat.

For a fixed exterior coloring, the cycle extends unless $k$ is odd and the $w_i$ all have the same color. Indeed, if two cyclically consecutive exterior colors differ, give the second cycle vertex the first exterior color and proceed around the cycle. Each subsequent vertex has at most two colors blocked, including the last, where two colored neighbors agree. If the exterior colors are constant, the cycle must alternate the two remaining colors, possible exactly at even length.

Delete an even cycle directly. For an odd cycle list the **distinct** exterior vertices once each in any order. For each possible first disagreement with the first vertex, identify the entire preceding prefix, add an edge from its representative to the differing vertex, and delete the cycle. A forced loop rejects that child. Every surviving coloring projects or extends by the preceding criterion. Zero children rejects. With $h$ distinct exterior vertices the drops are $k,k+1,\ldots,k+h-2$, with $h\le k$. At $k=3$ use $(3,4)$, at $k=5$ use $(5,6,7,8)$, and at $k\ge7$ use the geometric tail $\sum_{i\ge7}C^{-i}$ for $C=5281/4000$. Each sum is at most one by integer cross multiplication in the certificates. Reapply preprocessing after each change.

## 2. Forest and residual parameters

Build a forest embedded as a subgraph, without requiring its trees to be induced. Every internal vertex has tree degree at least four. Start empty. Attach any outside neighbor of an internal vertex as a leaf. Promote a leaf with at least three outside neighbors by attaching them all. Start a new tree at an outside vertex having at least four outside neighbors, attaching these neighbors. Repeat until none applies. All moves increase the number of covered vertices.

Call a tree special if it is a four-leaf star. Whenever an outside vertex $v$ with three outside neighbors touches a leaf $u$ of a nonspecial tree, replace that tree as follows. If its sole internal vertex has at least five leaves, retain the tree without $u$. Otherwise it has two or more internal vertices. Retain a star consisting of an internal vertex other than the parent of $u$ and all its tree neighbors, releasing the rest. In either case add the disjoint star centered at $v$ on $u$ and its three outside neighbors. Extend greedily again. Each replacement strictly increases the number of trees, which never exceeds $n$. This algorithm and all its searches are polynomial. These are choices of a subgraph of the input. They impose no coloring constraints.

Choose one internal root per tree. Let $p,q,r$ count roots, other internal vertices and leaves, and denote the leaf set by $R$. In the residual graph $H$ outside the forest, $S$ comprises vertices adjacent to a leaf, $T$ the others. Write $s=|S|$, $t=|T|$, and let $D$ be the degree-three vertices of $H$ in $S$, with $d=|D|$. By greedy maximality $H$ is subcubic, internal forest vertices have no outside neighbors, and a leaf has at most two outside neighbors. Thus every vertex in $T$ has degree three even in the input. Its induced graph is a forest by preprocessing.

Let $c$ be the maximum number of degree-three vertices in a component of $H$ (zero for empty $H$). Choose a greedy maximal matching of $G[R]$ of size $m$. These counts satisfy
$$
p+q+r+s+t=n,\quad d\le s,\quad 4p+2q\le r,\quad s\le2r,\quad
d\le8p,\quad t\le2s+d,\quad c\le d+t,\quad 2m\le r .
$$
The tree degree sum gives at least $2+2i$ leaves for $i$ internal vertices. Every $D$-vertex touches a special leaf and each such leaf sees at most two outside vertices. Finally $T$ sends at least $3t-2t=t$ edges to $S$, whose residual degree sum is at most $2s+d$. The other inequalities follow by inclusion, maximality or disjointness.

Color the internal forest top-down. The number of choices consistent with just the tree edges is $I=3^p2^q$. Ignoring other edges in estimating this number is safe. In the algorithm inconsistent assignments are discarded. Each leaf now has at most two available colors. Fixing a partial coloring always means enumerating all its permitted assignments, removing the fixed vertices, and forbidding their colors at remaining neighbors. Each completion restricts to one enumerated assignment, and the local color restrictions guarantee the converse.

## 3. Terminal algorithms

**CSP.** Pack disjoint closed neighborhoods of degree-three vertices in $H$. Greedy deletion of distance-two balls covers at most ten degree-three vertices per choice. In one component attaining the maximum $c>0$, join distinct such vertices in a simple auxiliary graph when linked by a path with only degree-two internal vertices. This auxiliary graph is connected and subcubic. Every original shortest path between its vertices compresses to a walk no longer than that path. Thus an auxiliary distance-three packing works in the original component.

Start with one auxiliary vertex. While the union of the chosen radius-two balls does not cover the graph, connectedness supplies a vertex exactly three steps from the chosen set. Add it. Its ball of size at most ten overlaps the old union in at least the two intermediate vertices of a shortest three-edge path. Hence $k$ choices cover at most $8k+2$ vertices. With the other components handled greedily, the total number $P$ of centers is at least
$$
(d+t)/10+c/40-1/4.
$$
When $c=0$ this inequality also holds. For every internal coloring, enumerate the three colors at each center. The centers and their three neighbors account for $4P$ distinct residual vertices. Each neighbor has at most two options, as do the forest leaves. Project out such variables by the rule in Section 6. The remaining ternary binary-constraint instance has at most $s+t-4P$ variables. With $L=2729/2000$ the self-contained CSP solver below gives, up to a polynomial and an absolute constant,
$$
I L^{s+t}(3/L^4)^{(d+t)/10+c/40}.
$$
Here $3/L^4<1$. An instance with fewer colors or incompatible center assignments only costs less.

**Matched leaves.** For each matched edge the two endpoint lists exclude the colors of their respective tree parents. Ignoring other restrictions, the number of ordered endpoint assignments is two for equal parent colors and three for different parent colors. This follows by removing equal pairs from the four possible list pairs. For a fixed internal coloring the product over the matching is an upper bound since its edges have disjoint endpoints.

Let $E_*$ consist of the matched edges with at least one endpoint on a special tree. At least $d/2$ distinct special leaves touch $D$. At most $r-2m$ leaves are unmatched, and each edge accounts for at most two of the remaining leaves. Hence $2|E_*|\ge d/2-r+2m$. This remains useful as a valid inequality when its right side is negative.

Fix the internal colors of every nonspecial tree, using only tree edges when estimating the enumeration. Order the special roots. Assign each edge of $E_*$ to its last special root in this order. A root receives $k\le4$ edges, and the $k$ values sum to $|E_*|$. When this root is reached, every other parent of such an edge has a fixed color, except for edges between its own children. For a fixed root color the latter edges contribute two choices each. For an earlier parent of color $b$ the count is $f(a,b)=2$ if the new root color $a=b$, and three otherwise.

For any fixed earlier history, summing the product over the three new root colors gives at most $A_k=2\cdot3^k+2^k$. Here is a finite exact proof. Use four slots, each either empty (factor one), a sibling edge (factor two), or a parent of one of three fixed colors (factor $f$). For each of the $5^4$ slot tuples and each new root color, multiply its four factors, sum the three products, and compare with $A_k$, where $k$ counts nonempty slots. The verifier and Lean enumerate all 625 tuples. Alternatively, replacing a sibling by a fixed parent cannot reduce any factor. If the three colors then occur $i,j,k-i-j$ times among the parents, the count divided by $3^k$ is the sum of $(2/3)$ to these three powers. Moving one occurrence from a smaller positive multiplicity to a larger multiplicity increases this sum, since for $u\ge v\ge1$ the increase is $(1-2/3)((2/3)^{v-1}-(2/3)^u)\ge0$. The maximum occurs with all parents the same color.

For $0\le k\le4$, $A_k^4\,243^k\le (3^{1+k})^4\,178^k$, by five integer comparisons. At $k=4$ the maximum sum is $178$, against the separate enumeration budget $243$. Induct from the last root backwards. The number of completions after any history is bounded by the product of the remaining $A_k$ because the next local sum is bounded uniformly over that history. Multiplication and a fourth root therefore bound the total by $3^{p_*+|E_*|}(178/243)^{|E_*|/4}$ for $p_*$ special roots. The other matching edges cost at most three each, and the internal enumerations of the other trees cost $I/3^{p_*}$. Write $H_0=178/243$. This argument covers shared parents, parallel edges between trees, and repeated conditioning. The complete product bound is formalized in the MatchedRoots module.

Thus the total number of internal and matched-endpoint colorings is at most
$$
J=I3^m H_0^{(d/2-r+2m)/8}.
$$
This counts a deterministic enumeration. The averaging is over its branches. To keep partial enumeration overhead polynomial per complete choice, enumerate using only tree and matched edges, all of whose partial choices extend to a full such choice, and check every other already fixed edge afterward.

**Two width costs.** First fix the unmatched leaves too, in at most $2^{r-2m}$ ways. Each component of $H$ has treewidth at most $c/6+O(1)$ by Section 5. Components can be solved independently with the lists induced by the fixed colors. The resulting cost is $J2^{r-2m}3^{c/6}$.

Alternatively keep the unmatched leaves $U$. They are independent, by maximality of the matching, and have at most two neighbors left, all in $H$. The sum of $[\deg-2]_+$ in the remaining graph starts at $d+t$ before adding $U$. Each added incidence on the $H$ side increases it by at most one, giving an upper bound of $d+t+2(r-2m)$. The resulting cost is $J3^{(d+t+2r-4m)/6}$. Both algorithms decide the original coloring question by the fixed-assignment equivalence. Run the fastest bound, or interleave all three machines until one finishes. This avoids any real-arithmetic comparison in the decision algorithm.

## 4. Exact optimization

Write $x=(p,q,r,s,t,d,c,m)$ and $M=131072$. Use logarithms to base two multiplied by $M$. The following integer rows majorize the logarithms of the three costs above, with the absolute multiplicative constants suppressed. The order is CSP, unmatched leaves retained, unmatched leaves colored.
```
207745 131072      0 58770 56037 -2733  -683      0
207745 131072  76607     0 34625 30946     0  54534
207745 131072 138430     0     0 -3678 34625 -69114
```
For the three primitive logarithms of $3,L,H_0$ the respective enclosing integer intervals are $[207744,207745]$, $[58769,58770]$, $[-58862,-58861]$. They follow by raising rational bases to the integer power $M$ and comparing to integer powers of two. For example use the lower bound on $\log L$ in the negative term of $\log(3/L^4)$ and the lower bound on $\log H_0$ in the coefficient of $r$. Round each resulting coefficient toward positive infinity. All parameters are nonnegative. The verifier reconstructs the rows, including signed coefficients.

Let $A$ have as its rows the left side minus the right side of the seven structural inequalities in Section 2, in displayed order, omitting the equality. Put $u=(1,1,1,1,1,0,0,0)$ and $B$ equal to the three rows just displayed. The LP maximizes $v$ subject to $v\mathbf 1\le Bx$, $Ax\le0$, $ux=1$, $x\ge0$ after normalization. An exact dual, written with common denominator $N=35109561378$, has numerators
```
eta  30627094690 2505509209 1976957479
xi   32070392505062 1378756887048461 0 8194796820191 6170953701966 47533847037105 0
z    1844366654840294
```
For these integer numerators $\sum\eta=N$, all multipliers are nonnegative and $\eta B=z u+\xi A$ **in every column**. Hence in unnormalized counts $N\min_i(Bx)_i\le zn$. Since $z<52535N$ and $2^{52535}4000^M\le5281^M$, the terminal cost is $O^*(C^n)$. Across preprocessing leaves the sum of $C^{n_{\rm leaf}}$ is at most $C^n$ by the branching inequalities. The preprocessing tree has depth at most $n$, including one-child reductions. This absorbs its polynomial overhead. Empty instances accept.

A coloring can also be returned in the stated time. Add a fresh palette triangle with vertices $b_0,b_1,b_2$. A constraint assigning a vertex color $i$ relative to the palette consists of edges to the other two palette vertices. A triangle uses three distinct colors, so these edges enforce exactly the requested choice. Start by deciding feasibility, then fix the input vertices one at a time using any of the three choices for which the decision algorithm accepts. At least one such choice exists by feasibility of the preceding prefix. Conversely every returned assignment is certified by the fully fixed instance. At most $3n+1$ calls have at most $n+3$ vertices, preserving $O^*(C^n)$.

**Comparison.** In the original deterministic LP replace $c/40$ in the packing exponent by $19c/660$, set $H_0$ to one in both width rows, use the positive root $\Lambda$ of $x^5=2x+2$, and include the paper's additive $10^{-9}\log3$ on both width rows (unscaled natural-log convention). The original dual and an exact primal point are checked in the verifier. The primal uses $p=24674/10^6$, $q=(1-37p)/3$, $r=4p+2q$, $d=s=8p$, $t=3s$, $m=r/2$, $c=d+t$. It puts the old optimum strictly between the logarithms of 1.32034 and 1.32035 when combined with the dual. On this face the matching and component bounds saturate, both width costs coincide, and the CSP cost meets them at the optimum along the face. The displayed rational point approximates that crossing. It witnesses a limitation of the LP relaxation. The headline improvement is exactly $3/20000$ in the exponential base.

For the exact active-set check, take the equalities $d=s$, $4p+2q=r$, $d=8p$, $t=2s+d$, $2m=r$ with all three cost rows tight. On the stated face $c=d+t$ too. In the dual set the multipliers on $s\le2r$ and $c\le d+t$ to zero and solve all eight column equalities and $\sum\eta=1$. The verifier inverts the resulting nine-dimensional matrix with rational approximations to the three logarithms, and checks the inverse exactly. For the true matrix $T$ and computed inverse $R$, it bounds $\|I-RT\|_\infty$ by $h<1$. The geometric series gives a unique exact dual solution within $h\|y\|_\infty/(1-h)$ of the rational solution $y$. This radius is smaller than each required positive multiplier. On the primal face the width rows coincide, and the difference from the CSP row is affine in $p$. Its signs differ at $246/10000$ and $248/10000$, where the other inequalities hold throughout the segment. Thus an exact feasible crossing exists. Its objective equals the feasible dual by the column identities and tight rows, proving optimality and identifying the active constraints. The log intervals for this comparison use $\log x=2\sum_{j\ge0}z^{2j+1}/(2j+1)$, $z=(x-1)/(x+1)$, obtained by integrating the geometric series. After $k$ terms the absolute remainder is at most $2|z|^{2k+1}/((2k+1)(1-z^2))$.

For the CSP-only route the published weighted analysis balances $(1+\epsilon,4)$ with $(3-\epsilon,4-\epsilon,4-\epsilon)$. Substituting the latter split into the first child of the former produces $(4,4,5,5)$. Its positive root is above 1.3644300 and below 1.3644302. Merely passing the larger decimal 1.364438 would therefore be inconclusive. The solver below only needs the slightly looser rational $L$.

## 5. Constructing the width decomposition

We prove the algorithmic bound used above. A tree decomposition consists of vertex bags indexed by a tree. It requires every graph vertex to occur in a nonempty connected set of bags and the ends of every edge to share a bag. Width is the largest bag size minus one. A path of bags is allowed.

First consider a graph with maximum degree three on $N$ vertices. We construct an ordering with at most $N/6+O(1)$ crossing edges at every prefix. Use radius $R_0=5000$ and ratio $b=12/17$. The vector at $v$ has coordinate $b^{\operatorname{dist}(v,w)}$ at $w$ within distance $R_0$, and zero elsewhere. Normalize it to Euclidean norm one. On the overlap for adjacent vertices, the ratio of corresponding positive coordinates before normalization lies in $[b,1/b]$. Their product is at least $b/(1+b^2)$ times the sum of their squares. Only the last sphere can be missing from the overlap. It contains at most $3\cdot 2^{R_0-1}$ vertices, so its squared mass is at most $\delta=(3/2)(288/289)^{R_0}$, and the total squared mass is at least one. Summing the product bound and using the arithmetic-geometric mean inequality, the normalized inner product is at least $(408/433)(1-\delta)>941/1000$. The last comparison uses integer powers.

Take the inner products of these unit vectors with a vector of independent standard normal coordinates. Each label has the same continuous standard normal law. For an edge its two labels $X,Y$ have correlation $\rho>941/1000$. At threshold zero rotate the two coefficient vectors into a plane. Rotational invariance makes the direction uniform on its circle. The two sectors giving opposite signs have total angle $2\arccos(\rho)$, giving disagreement probability $\arccos(\rho)/\pi$. At any common threshold $t$ the disagreement probability is no larger. Indeed $(X+Y)/2$ and $(X-Y)/2$ have orthogonal coefficient vectors, hence are independent normals by the same rotational invariance. Conditional on the second, disagreement requires the first to lie in an interval centered at $t$ of fixed length. The symmetric unimodal density puts the most mass on the interval centered at zero. The degenerate equal-label case contributes zero. Since $8(941/1000)^3-6(941/1000)>1$, the triple-angle formula and monotonicity of $4x^3-3x$ for $x>1/2$ give $\arccos(941/1000)<\pi/9$. Thus the per-edge probability is uniformly strictly below $1/9$.

Here is a deterministic finite version, including how to obtain the constants without a real-number oracle. Choose a rational $a$ strictly between that probability bound and $1/9$, and rational $b_0>0$ so that $3a/2+3b_0<1/6$. Choose finitely many rational thresholds so that every interval, including the tails, has standard normal probability strictly below $b_0$. Form a uniform finite table approximating each independent normal coordinate by rounding $2^j$ midpoint quantiles to multiples of $2^{-j}$ as $j$ increases. Coupling to a common uniform draw gives coordinatewise convergence almost surely. Each relevant linear form has a continuous normal limit, so comparisons at fixed thresholds converge in probability (split into a small neighborhood of the threshold and its complement). There are finitely many local ball types at this fixed degree and radius. Hence one finite table gives crossing probability at most $a$ and bin probability at most $b_0$ for every type. For an effective construction, enumerate rational $a,b_0$, finite threshold sets and finite rational tables together. Test the two local inequalities exactly by enumerating assignments to balls and unions of two adjacent balls. Normalization requires comparing a rational to a rational multiple of a square root, decided by signs and squaring. Enumerating all subcubic graphs up to twice the maximum ball size suffices because each needed ball or union is realized by its induced subgraph, since its defining shortest paths stay inside it. The search terminates by the strict margins just proved. Its cost is a fixed constant independent of the input.

For each grid threshold count crossing edges, and for each bin count vertices in it. Under independent uniform table entries each count $Q$ is a sum of $O(N)$ zero-one local functions. Each summand overlaps the coordinate support of only a bounded number of others. Disjoint pairs have zero covariance. Thus $\operatorname{Var}Q=O(N)$. Deterministically choose the entries one at a time to minimize the conditional expectation of $\sum_Q(Q-\mathbb E Q)^2$, using the original unconditional means in this expression. Its initial value is $O(N)$, and one choice at each step attains at most the current average. For exact evaluation expand the squares, and enumerate the unfixed coordinates of each pair of local summands, a constant-size set. This takes polynomial time. At termination every count deviates by $O(\sqrt N)$ from its mean. Sort vertices by bin, arbitrarily within ties. A prefix cuts at most the crossing count at the preceding threshold plus three times the size of the current bin (initial crossing count zero). This gives at most $(3a/2+3b_0)N+O(\sqrt N)\le N/6+O(1)$. For the last inequality maximize $K\sqrt N-\eta N$ for fixed $\eta>0$. No random bits enter the algorithm.

The bag for an introduction consists of the new vertex and all earlier vertices having a neighbor yet to be introduced, counted just before the introduction. Those earlier vertices inject into crossing edges by choosing one outgoing edge each. This is a path decomposition with width at most the cut bound.

For an arbitrary graph split each vertex of degree $k>3$ into a path of $k-2$ vertices. Distribute the $k$ old incidences with two at each end and one at each internal path vertex. The path vertices all have degree three. Others retain their degrees. The resulting subcubic graph has exactly $D_3=\sum_v[\deg(v)-2]_+$ degree-three vertices. To get a bound in terms of $D_3$, peel degree-zero or degree-one vertices, then suppress degree-two chains between branching vertices, keeping the simple core on surviving degree-three vertices. Components consisting only of cycles have width two. Loops in the core mean a chain returns to its starting vertex and parallel chains may be represented by one core edge. Apply the ordering bound to the simple core of at most $D_3$ vertices. Restore each chain with end vertices $u,v$ from a core bag containing both (just $u$ for a loop) by attaching a path of bags containing the ends and consecutive chain vertices. These bags have size at most four. Restore peeled vertices in reverse order with a singleton or a two-vertex bag attached where its surviving neighbor occurs. Disconnected decompositions can be joined arbitrarily. Finally contract each splitting path by replacing all its names with the original vertex in every bag. Adjacent names had intersecting bag subtrees, so their union is connected and bag sizes do not increase. This proves treewidth at most $D_3/6+O(1)$ constructively. In a subcubic component $D_3$ is just the count of degree-three vertices.

Given lists and a rooted decomposition, keep one Boolean entry per permitted assignment to a bag. The entry requires all internal edges of the bag to be proper and, for each child bag, some true entry agreeing on the intersection. Compute the projections onto each intersection once, so the cost per bag/edge is polynomial times $3^{w+1}$. Connectedness of the bags for each vertex implies that distinct child interiors share information only through the parent. The edge covering property puts every constraint in a bag. Induction thus proves both directions of the test, including empty bags or lists.

## 6. An explicit binary-constraint solver

A literal is a variable-value pair. A simple edge between literals of different variables forbids their joint selection. A solution selects one literal per variable with no conflict. Same-variable constraints on different values are vacuous and a self-conflict bans its literal. Denote an individual literal below by a capital letter. Selecting it fixes its variable and forbids its neighbors. Forbidding it removes just that choice. All tests may scan the instance exhaustively in polynomial time. We allow domains of size four internally.

**Projection and free changes.** Reject an empty domain and force the value of a singleton. For a two-value variable delete it and forbid every pair consisting of a blocker of its first value and a blocker of its second. Include unary bans from repeated blockers. Exactly the assignments blocking both values are thereby removed. Duplicates are coalesced, so there are at most quadratically many constraints. A value conflicting with an entire other domain is impossible. A value whose neighborhood contains that of another value of its variable may be discarded by switching to the latter. Also, for any set of at most three variables, if there is a compatible tuple on them whose selected literals have no conflict outside the set, fix it. Any solution can be changed to this tuple without touching other variables. This includes unconstrained literals. Apply these simplifications whenever necessary before the following case analysis. In describing a composite branch, defer projection until after its explicitly prescribed restrictions, except when otherwise indicated.

Use weight $0,21,40$ for domains of size at most two, three, four respectively. For a size $j=3,4$ write $W_j=21,40$ and $\ell_j=21,19$ respectively. Selecting a variable earns $W_j$ and removing a single value earns $\ell_j$. Only count a variable twice when explicitly accounting for its successive domain sizes. A positive one-child drop is always affordable. Projection of a zero-weight variable reduces the variable count. The scale is 21 units per input variable. In the following vectors each entry is a **lower** bound on the weight removed. Infeasible children can always be omitted.

**Degree one.** Let $A$ have sole neighbor $B$. If $B$ too has degree one, every solution may be made to use exactly one of them by recoloring the first variable to $A$ whenever neither was used. For arities $(3,3)$ replace the two variables by one four-valued variable whose choices are each of the two alternatives to $A$ paired with $B$, or each of the two alternatives to $B$ paired with $A$. Retain the outside conflicts of each tuple. This bijects with normalized local choices and drops two units. Otherwise select $A$ or select $B$, dropping $(W_a+\ell_b,W_b+\ell_a)$ where $a,b$ are the arities. If $B$ has further neighbors all on the variable of $A$, a value there also constrained by $B$ is dominated by $A$. In the remaining case select $B$, or forbid $B$ and safely select $A$. The drops are $(W_b+\ell_a+19,\ell_b+W_a)$.

**Multiple adjacency.** If a literal conflicts with all but one value of another variable, it implies the surviving literal. Work with the directed graph of these implications. A target $B$ with no outgoing implication has at least two conflicts by the previous rules. Two distinct neighbor variables cost at least 38 units when $B$ is selected. If both conflicts hit a single variable, that variable must be four-valued and its drop to two costs 40. Forbidding $B$ forces its predecessor to be forbidden. The vector is $(W_b+38,\ell_b+19)$. If each target has a successor, follow arcs to a directed cycle. Its literals are either all taken or all absent. If inconsistent or demanding two different values of one variable, forbid one of them. Otherwise they belong to distinct variables. If their tuple has no outside conflict, fix it. When an outside conflict exists, branch by selecting all or forbidding all. For any two participating arities $a,b$ the drops are at least $(W_a+W_b+19,\ell_a+\ell_b)$. The cycle cannot have length one. Finally, in the absence of implications and impossible literals, a multiple adjacency must hit exactly two choices in a four-valued domain. Restrict that domain to the hit pair or its complement. In the former child forbid the attacking literal. The drops are at least $(59,40)$. Henceforth all neighbors of any one literal belong to distinct variables.

**High degree and mixed edges.** A four-valued literal of degree at least three gives select/forbid drops $(97,19)$. A three-valued literal of degree at least four gives $(97,21)$. Remaining literal degrees are two or three, and degree-three literals have three-valued variables.

First handle a degree-three literal $A$ adjacent to a literal $B$ on a four-valued variable. Here $B$ has degree two. Next handle a degree-three $A$ adjacent to a degree-two $B$ on a three-valued variable, after the first type has been exhausted. In both cases write $C'$ for the other neighbor of $B$. Its variable differs from both the first two. In the second type all neighbors of $A$ have arity three.

If $C'$ is **not** a neighbor literal of $A$, make three children. The first selects $A$, the second forbids $A,C'$ and selects $B$, and the third forbids $A$ and selects $C'$. With $A,C'$ absent the recoloring to $B$ is safe. In the last child the drop includes $21+W_{c'}+\ell_b$ and at least 19 more, unless the child rejects or the prior free-tuple rule applies. Here is the additional charge. A second neighbor of $C'$ other than $B$ hits a fresh variable unless it belongs to the variable of $A$. In that exceptional case it hits a different value from $A$, forcing the third value on that variable. This forced literal has at least two neighbors on distinct variables. One is outside the triple, or one hits the variable of $B$ (it cannot hit $B$ itself, already fully incident). A second loss on a four-valued $B$-variable earns 21 more. On a three-valued one it forces the last value. Now all three variables are assigned. Reject an inconsistent tuple. A conflict outside the triple earns at least 19, and a consistent tuple without such a conflict passes the original free-tuple test. This reasoning also covers extra incidences among different choices of the same three variables. For $b=4$ the conservative vector is $(78,80,80)$. For $b=3$ use $(84,63,82)$ if $c'=3$ and $(84,61,101)$ if $c'=4$.

If $A,B,C'$ form a triangle, one may select each of its three literals in turn since, absent the other two, $B$ can be used. For $b=4,c'=4$ use $(78,80,80)$. For $b=4,c'=3$ with $C'$ of degree three use $(80,82,80)$. If instead $C'$ has degree two and the third neighbor $X$ of $A$ has arity three, use $(82,82,61)$. If $X$ has arity four, use $X$ in the role of $B$. Its other neighbor cannot be either $B$ or $C'$, whose degrees are exhausted, so this is the preceding nontriangle case. For $b=3$ the triangle has only three-valued variables. If $C'$ has degree three, the vector is $(84,63,84)$. If both $B,C'$ have degree two, select $A$, or forbid $A$ and merge the now isolated edge $BC'$. The drops are $(84,23)$. In particular, projection is unnecessary before the merge.

**Cubic literal components.** All remaining connected literal components are regular of degree two or three, because no mixed edge remains. Cubic literals and all their neighbors have ternary domains. If a variable has two or more cubic literals, branch on its three values. Two choices each remove four ternary variables from the positive measure. The third removes its own 21 plus at least two neighbor losses of 19 each. Use $(84,84,59)$. Consequently no variable occurs twice among the cubic literals, even across components.

A cubic component on four literals is a clique, deferred to the terminal matching. A larger connected simple cubic component has nonadjacent vertices. The first two edges of a shortest path between such vertices give a pair $A,E$ at distance two. Fix a common neighbor $B$. If $E$ sees all three neighbors of $A$, select $E$ and safely take $A$, or forbid $E$. The drops are $(105,21)$. Otherwise consider the branch selecting $E$ (drop 84) and the branch forbidding it (drop 21). In the latter, $B$ has two neighbors $A,U$, and $A$ still has three. All literal names in this component denote distinct variables. If $U$ is not adjacent to $A$, select $A$, or forbid $A,U$ and select $B$, or forbid $A$ and select $U$. In the last subchild $U$ still has at least two neighbors, $B$ and one other distinct from $A,E$. The additional drops are $(84,63,84)$. If $U$ is adjacent to $A$ but not $E$, branch on the triangle $A,B,U$ with the same additional drops. Thus the combined vector is $(84,105,84,105)$ in both cases.

The remaining pattern has adjacent $B,U$, each with exactly the neighbors given by the other one and $A,E$. Let $D,X$ be the third neighbors of $A,E$, respectively. They are distinct (the three-common-neighbor case was handled), and $A,E$ are nonadjacent. Use four children.

- Forbid $A,E$ and merge the isolated ternary edge $BU$. Drop 44.
- Select both $A,E$. The four distinct literals $B,U,D,X$ are forbidden. Drop 126.
- Select $A,X$, or symmetrically $E,D$. In the first case $A$ accounts for itself and $B,U,D$. In addition $X$ accounts for itself, $E$, and a fresh neighbor because neither $B$ nor $U$ can touch $X$, and at most one other neighbor of $X$ is $D$. Thus each child drops at least 147.

For completeness, a solution selecting just $A$ among $A,E$ can be changed to select $E$ as well unless $X$ is selected, since $B,U$ are already blocked. The other single-selection case is symmetric. Every child is a restriction with an equivalent optional merge. This gives $(44,126,147,147)$ and avoids using the numerical bound for $(1,6,7)$ in the 2000 preprint. In fact $x^{-1}+x^{-6}+x^{-7}>1$ at $x=1.3645$.

**Cycle components.** These components are simple cycles. Any three consecutive literals have distinct variables. First defer triangles to matching. In a longer cycle, if distinct literals three positions apart belong to the same variable, one of the two middle literals can be used. Indeed, if neither is used, its respective outer neighbor must be used to prevent each safe recoloring, and the two outer neighbors cannot both be used. Branch on the two middle literals, each dropping at least 59.

Otherwise, if five consecutive literals have distinct variables, denote them $V,B,C',D,E$. Select $B$, select $C'$, or select both $V,D$. The same recoloring argument proves coverage. In the third child the distinct neighbors $B,C',E$ are blocked. For the five arities $(v,b,c',d,e)$ the vector is
$$
(W_b+\ell_v+\ell_{c'},\quad W_{c'}+\ell_b+\ell_d,\quad
W_v+W_d+\ell_b+\ell_{c'}+\ell_e).
$$
Reverse the sequence if only its last variable is four-valued. This leaves 31 arity patterns.

In all other cycles the variable sequence has period four because the fifth position must repeat the first since repeats at distances one, two and three have been excluded. This argument also covers a four-cycle by indexing cyclically. There are four distinct variables and the length is $4j$, $1\le j\le4$. For $j=1$ select either opposite pair. Any independent selection in the cycle extends to such a pair by recoloring, and each drop is at least 80. For $j\ge3$ positions $0,2,5,7$ give independent representatives of all four variables, so fix them all. For $j=2$ the component can accommodate **any three variables**. Indeed, positions $0,2,5$ give three different residues and rotation covers each omitted residue. Four representatives would be a size-four independent set of an eight-cycle. The four unchosen positions must each separate consecutive chosen positions, forcing alternation, which uses only two residues. Thus the feasible variable subsets are exactly those of size at most three. Defer this component with capacity three.

**Terminal decision.** Each deferred clique (triangle or four-clique) has capacity one, and the eight-cycle has capacity three. Create a bipartite graph from variables to slots, connecting a variable to all slots of each component in which it occurs. A covering matching yields a solution by the component properties. Conversely a solution allocates its variables to distinct slots. There are no cross-component literal conflicts. To find the matching start empty, enlarge along any alternating path from an unmatched variable to a free slot, and stop when none exists. If a larger matching existed, the symmetric difference with it would contain such an augmenting path because the alternating path and cycle components cannot all have nonpositive gain. This proves the polynomial test, including empty instances.

**Time.** Every domain, component, implication, witness and local assignment used above has a polynomial search, and terminal matching is polynomial. At a recursive split the sum of $\theta^{-\Delta}$ is at most one, with $\theta=25372737/25000000$ and integer drops measured in the preceding units. The 43 distinct sorted vectors and $\theta^{21}\le2729/2000$ are checked by integer arithmetic in Python and Lean. For the listed CSP vectors the verifier bounds every branch sum strictly below $99997/100000$. For maximum drop $h$, the check is $\sum_{j}25000000^{j}25372737^{h-j}\le25372737^h$. The smallest positive weight drop is at least one. Zero-weight eliminations between splits only reduce the number of variables. Hence the total nodes are polynomial times $\theta^{21N_3}$ from a ternary $N_3$-variable input. This proves the CSP bound used in Section 3.

## Sources and verification

The forest parameterization, three terminal strategies and comparison LP come from Yamano and Shibuya. The weighted CSP analysis builds on Beigel and Eppstein. The width construction uses the correlated-label cut argument of the Sparse Pathwidth manuscript, with a rational distance kernel and a finite conditional-expectation construction given above. [Yamano and Shibuya, Sections 4 and C](https://arxiv.org/html/2611.03115v1) · [Beigel and Eppstein, Sections 3 and 5](https://arxiv.org/html/cs/0006046v1) · [Sparse Pathwidth, short cut-sweep proof](https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/03-warmup.html)

Run `python verify_bounds.py` at the project root and `lake build` in `lean/` with the pinned toolchain. The three Lean modules prove the numerical and dual certificates, weighted domain losses, binary projection equivalence, the eight-cycle capacity, the matched-root product bound and the geometric-tail inequality. The mathematical proofs of the Gaussian construction, general graph algorithm and full CSP case analysis are in this document. The finite audits compare the terminal algorithms and the recursive decisions against brute force. The all-orders conclusions follow from the proofs.

## Verification output

The following transcripts are from the exact verifier and a clean Lake build on Lean 4.24.0. Both commands exited with status zero. The axiom reports cover all 36 theorem declarations in the three source modules.

### Python verifier

```text
LP: 8/8 exact column identities; objective 1844366654840294/35109561378 < 52535 in scaled units.
Base 5281/4000; margin 3/20000. Graph branch budgets and CSP factor PASS.
CSP: all 43 distinct branching budgets, measure scaling, cut constants PASS.
Local CSP: 32768 two-variable domain/matrix instances, 354 branch and boundary checks, 148 cycle patterns.
Integrated CSP: 4728 instances checked at every recursive node (26 rule labels).
Search witness: 54 palette extension checks.
625 root slot tuples: 625 passed; 4096 matching instances; 2317 mixed-branch collision patterns.
Old LP: positive optimal basis and all three tight time rows certified.
Old deterministic LP: 1.32034 < exp(optimum) < 1.32035 (exact primal/dual).
Binary CSP projection: 36864 complete boundary assignments.
Cycle extension: 29511 exterior color strings.
Matched-star counting: 1231 multigraph patterns.
All terminal routes: 12 sixteen-vertex graphs.
Cubic CSP: 1824 witnesses; all four structural cases covered.
33868 labeled simple graphs through order 6; 164829 low-degree/star checks; 12912 list-DP checks; 71 cubic packing checks.
```

### Clean Lean build

```text
ℹ [2/5] Built RuleAudit (15s)
info: RuleAudit.lean:94:0: 'RuleAudit.restrictDistinct' depends on axioms: [propext, Quot.sound]
info: RuleAudit.lean:95:0: 'RuleAudit.forbidOne' depends on axioms: [propext, Quot.sound]
info: RuleAudit.lean:96:0: 'RuleAudit.selectLiteral' depends on axioms: [propext, Quot.sound]
info: RuleAudit.lean:97:0: 'RuleAudit.arityBranches' does not depend on any axioms
info: RuleAudit.lean:98:0: 'RuleAudit.fiveDistinct' does not depend on any axioms
info: RuleAudit.lean:99:0: 'RuleAudit.projectedSolution' depends on axioms: [propext, Classical.choice, Quot.sound]
info: RuleAudit.lean:100:0: 'RuleAudit.lowDegreeExtension' depends on axioms: [propext, Quot.sound]
info: RuleAudit.lean:101:0: 'RuleAudit.cycle8Capacity' depends on axioms: [propext]
ℹ [3/5] Built MatchedRoots (19s)
info: MatchedRoots.lean:92:0: 'MatchedRoots.localCap' depends on axioms: [propext]
info: MatchedRoots.lean:93:0: 'MatchedRoots.sizeBound' does not depend on any axioms
info: MatchedRoots.lean:94:0: 'MatchedRoots.capFourth' depends on axioms: [propext, Quot.sound]
info: MatchedRoots.lean:95:0: 'MatchedRoots.countBound' depends on axioms: [propext]
info: MatchedRoots.lean:96:0: 'MatchedRoots.occupiedBound' depends on axioms: [propext, Quot.sound]
info: MatchedRoots.lean:97:0: 'MatchedRoots.productFourth' depends on axioms: [propext, Quot.sound]
info: MatchedRoots.lean:98:0: 'MatchedRoots.matchedEnumeration' depends on axioms: [propext, Quot.sound]
ℹ [4/5] Built ColorBound (8.5s)
info: ColorBound.lean:222:0: 'ColorBound.terminalExponent' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:223:0: 'ColorBound.basePower' depends on axioms: [propext]
info: ColorBound.lean:224:0: 'ColorBound.geomBound' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:225:0: 'ColorBound.longCycleBudget' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:227:0: 'ColorBound.oneValueLoss' does not depend on any axioms
info: ColorBound.lean:228:0: 'ColorBound.isolatedMerge' does not depend on any axioms
info: ColorBound.lean:229:0: 'ColorBound.cspBudgets' does not depend on any axioms
info: ColorBound.lean:230:0: 'ColorBound.widthConstants' does not depend on any axioms
info: ColorBound.lean:231:0: 'ColorBound.primitiveBounds' does not depend on any axioms
info: ColorBound.lean:232:0: 'ColorBound.cspFactor' does not depend on any axioms
info: ColorBound.lean:233:0: 'ColorBound.cycleBudgets' does not depend on any axioms
info: ColorBound.lean:234:0: 'ColorBound.cycleDecrease' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:235:0: 'ColorBound.starCharge' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:236:0: 'ColorBound.packingMeasure' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:237:0: 'ColorBound.starDecrease' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:238:0: 'ColorBound.leafPair' does not depend on any axioms
info: ColorBound.lean:239:0: 'ColorBound.moment' does not depend on any axioms
info: ColorBound.lean:240:0: 'ColorBound.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ColorBound.lean:241:0: 'ColorBound.rowRounding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ColorBound.lean:242:0: 'ColorBound.dual' depends on axioms: [propext, Quot.sound]
info: ColorBound.lean:243:0: 'ColorBound.dualMargin' does not depend on any axioms
Build completed successfully (5 jobs).
```
