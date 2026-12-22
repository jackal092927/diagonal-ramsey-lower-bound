# Lean proof map

[Ramsey.lean](Round2/Ramsey.lean) proves the fixed bound, the family and the liminf. [CheckTargets.lean](CheckTargets.lean) checks their expanded statements in a separate import. [Audit.lean](Audit.lean) checks the dependencies of the whole library. All names below live in the namespace `Round2`. Step and equation numbers refer to Section 2 of [the paper](paper/main.pdf).

## Exact claims

[Graph.lean](Round2/Graph.lean) defines `Forces k n` using all simple graphs on `Fin n`, with a clique or an independent set of exactly $k$ vertices. The two-parameter recursion proves finiteness. `R_least` identifies the minimum, `avoids_iff` gives its avoidance characterization, and `floor_bridge` gives the strict real inequality at a nonnegative threshold. [Edges.lean](Round2/Edges.lean) proves the bridge from Boolean assignments on two-element subsets.

For fixed real $x$, write
$$
N(x,k)=\frac{\sqrt2}{\exp(1)}\,2^{(k:\mathbb R)/2}
  (k+\tfrac12\log k+\tfrac12\log(2\pi)-2+\log x).
$$

[Target.lean](Round2/Target.lean) defines `Lower x` as $N(x,k)<R(k,k)$ eventually over natural $k$. The exponent is real and the logarithms are natural.

| Declaration | Conclusion |
| --- | --- |
| `diagonal_ramsey_fixed` | `Lower (17/40)`, with the full inequality in its type. |
| `diagonal_ramsey_family` | For every fixed real $0<x<\xi$, `Lower x`. The cutoff for $k$ may depend on $x$. |
| `diagonal_ramsey_graphs`, `diagonal_ramsey_graphs_family` | Eventually there is a graph on $\lfloor N(x,k)\rfloor$ vertices with no clique or independent set of size $k$, for $x=17/40$ and for the family respectively. |
| `diagonal_ramsey_liminf`, `equation_14` | In the extended reals, $\liminf_{k\to\infty}(eR(k,k)/(\sqrt 2\,2^{k/2})-k-\tfrac12\log k)\ge\tfrac12\log(2\pi)-3+(1+\log\xi)$. The first declaration simplifies the constant to $\tfrac12\log(2\pi)-2+\log\xi$. |

[Discount.lean](Round2/Discount.lean) defines $C(x)=\int_0^1\exp(-xt)\,dt$ and $B(x)=\int_0^1 C(xt)\,dt$. `root_unique` and `xi_spec` prove existence and uniqueness of the zero of $\log x+xB(x)+(1-x)C(x)$ in $(0,1)$. `family_to_limit` takes the liminf first and then approaches $\xi$ from below.

[Enclosure.lean](Round2/Enclosure.lean) proves $0.42661715923688<\xi<0.42661715923689$ and $0.14813174949<1+\log\xi<0.14813174950$. A 16-term exponential polynomial with uniform error $10^{-17}$ on $[0,1/2]$ is integrated once and twice. The logarithm bounds follow from comparisons of exponentials using 20 terms and a remainder bound. Lean checks the rational inequalities. `decimal_lower` specializes the family to $x=0.42661715923688$. The project proves eventual bounds. It does not establish the review's suggested explicit cutoff $2^{1000000}$ or an eventual strict bound at $\xi$.

## How the counting estimate enters the proof

The finite counting statement is `Standard.CountEstimate x p` in [Counting.lean](Round2/Counting.lean). For all sufficiently large $k$, put $u=$ `Standard.params x p k`. In **each** of the following cases the proof constructs a finite `Aux.Table` $D$ with the inequality below.

1. A single variable in $U$ is exposed. The old family is empty and the conditioning event is the universe.
2. An admissible additional event $a$ is pinned. Its support is $W$, its pivot is outside $U$, and the old family $\mathcal B$ satisfies the pivot cap with $a\notin\mathcal B$ and $\mathcal B\cup\{a\}$ admissible.

Write $\nu$ for the draw conditioned on the pin, $m=\binom k2$, $h=\lceil(\log m)^2\rceil$, $R_{\rm tag}=p.\mathrm{labels}$, $\rho=\lambda e^{2/m}/p.z$ and $P_*=p.z\,e^{p.a+p.v}/(1-p.z\,e^{p.a+p.v})$. The counting inequality is

$$
\underbrace{\sum_{S}\nu(\mathrm{exceptional}(S,W))
 +3\sum_{d\in D.\mathrm{trees}}\prod_{i\in d.\mathrm{nodes}}\mathrm{nodeCost}(d,i)}
 _{\text{Aux.costSum}}
 \ \le\ \underbrace{m^{-100}+3mP_*(m^{-50}+R_{\rm tag}\rho^{h+1})}
 _{\text{Standard.rhs}}.
$$

Here $S$ ranges over the bounded supports in $U$ meeting $W$. The event `Rule.exceptional` means an inclusion-minimal failure on $S$ with no matching single-hit tree on $S$. The complete first sum is now bounded by $11/m^{299}$ for all sufficiently large $k$.

[MarkedEstimate.lean](Round2/MarkedEstimate.lean) separates the exceptional events from the marked trees. [MarkedBound.lean](Round2/MarkedBound.lean) proves `Standard.marked_estimate`. For every certified set of rates, eventually every such scenario and every table with distinct keys satisfies
$$
 \underbrace{3\sum_{d\in D.\mathrm{trees}}\mathrm{shapeCost}(d)}_{\text{u.markedSum D}}
 \le \underbrace{3mP_*(m^{-50}+R_{\rm tag}\rho^{h+1})}_{\text{Standard.markedBudget}}.
$$

1. `Standard.normalized_tables` constructs a table with no duplicate key and proves `localSum ≤ costSum ≤ shapeSum` in both scenarios. [ShapeSum.lean](Round2/ShapeSum.lean) still sums over actual marked embeddings.
2. `Params.split_shape` splits that sum. `Standard.count_estimate` combines `Standard.exception_bound` and `Standard.marked_estimate` using $11/m^{299}\le m^{-100}$ eventually. `Standard.estimate_D` gives the bound on the local integrals.
3. `Standard.price_of_estimate` combines the local bound with `overhead_bound` and `rhs_small`. `Params.covered` supplies both covers used by `exposure_7`. `Standard.lower_of_cert` now needs only a rate certificate.
4. `fixed_lower` applies this result to `cert_fixed`. `family_lower` takes the certificate from `cert_exists` after fixing $x$. `limit_lower` applies `family_to_limit`. The three final theorems have no counting, exposure or certificate hypotheses.

## Checked components and scope

| Part | Lean files and results | What is established |
| --- | --- | --- |
| Recolouring | [Record](Round2/Record.lean), [Recolor](Round2/Recolor.lean), [Support](Round2/Support.lean) | A greedy run, explanations counting link occurrences with multiplicity, the stopping bound `Rule.Safe.short` and the extraction `Rule.ramsey` from a safe sample. `Rule.failure_minimal` localizes any failure to a small support meeting $W$. |
| Probability model | [Product](Round2/Product.lean), [Probability](Round2/Probability.lean), [Patterns](Round2/Patterns.lean), [Selection](Round2/Selection.lean) | Product draws, measurability, independence by splicing and a pinned split. The colour is fair, weights have Lebesgue law on $(0,1]$, and tags are uniform on $1,\ldots,R_{\rm tag}$. |
| Geometry and (1), (5) | [Geometry](Round2/Geometry.lean), [Decay](Round2/Decay.lean), [Overlap](Round2/Overlap.lean) | Codegree, local mass and touching-event mass. `Edge.overlap_decay` bounds the envelope for twice (1) by $4k^6/2^{k/4}$ eventually. This handles the overlap of one fixed block with a second block. |
| Replacement | [Replacement](Round2/Replacement.lean), [Exposure](Round2/Exposure.lean), [Alternatives](Round2/Alternatives.lean) | `Tree.select` minimizes size then rank sum. `Tree.replace` and `Tree.Selected.avoid` give `Tree.inclusion_A` and the concrete `Aux.inclusion_pool`. Selection stays in the premise. The marked path and required labels survive. The incoming link may itself be the unique hit. |
| Integration, (8), (10) | [Integration](Round2/Integration.lean), [CandidateMass](Round2/CandidateMass.lean), [Fresh](Round2/Fresh.lean), [TreeTerm](Round2/TreeTerm.lean) | The final proof applies `fixed_support` in `term_bound` for each fixed support. `Tree.integration_B` proves the corresponding specialized formulation separately. `Aux.Marking.sound` supplies the concrete enlarged family, support loss and pivot bounds. The fresh probability uses joint avoidance of all alternatives, even with overlapping supports. |
| Induction (3)–(7) | [Subtraction](Round2/Subtraction.lean), [Induction](Round2/Induction.lean), [Cover](Round2/Cover.lean), [Finite](Round2/Finite.lean) | `large_family` and `cap_bound` handle the large-family case. `simultaneous` proves the exact ratio $1-\delta$, the iterated deletion estimate and (4) given the two exposure inputs. `exposure_7` uses a `Cover` with a total budget. `Params.finite_of_covers` gives positivity and $n<R(k,k)$ under its displayed hypotheses. |
| Actual finite enumeration | [Enumeration](Round2/Enumeration.lean), [Budget](Round2/Budget.lean), [Reduction](Round2/Reduction.lean), [Representatives](Round2/Representatives.lean) | `Standard.fixed_enumerated` and `family_enumerated` construct sound covering lists before the sum estimate. `Aux.Table.reduce` keeps one representative per test, size, rank sum and collection of active group events. `ListOfTerms` lacks the final sum field of `Cover`. |
| Integration of each marked tree | [Groups](Round2/Groups.lean), [Density](Round2/Density.lean), [NodeFactors](Round2/NodeFactors.lean), [NodePrice](Round2/NodePrice.lean), [RootPrice](Round2/RootPrice.lean), [Positions](Round2/Positions.lean) | The groups partition the support, one hit costs at most 3 once, independent integrations give `nodeCost`, and `normalize_tree` bounds the product. The colour cost per fixed root colour is $2^{-1-s(m-1)}$. The minimum positions cost at most $m^{1-s}e^{2s/m}$. |
| Labels | [Masks](Round2/Masks.lean), [CliqueLinks](Round2/CliqueLinks.lean), [CliqueAverage](Round2/CliqueAverage.lean), [Parent](Round2/Parent.lean) | Tagged and untagged links cost $1/R_{\rm tag}$ and $1-1/R_{\rm tag}$. `mask_total` sums all masks on any fixed link set to one. `Params.attachment_eq` identifies charged costs with the actual rank or degree. `Standard.clique_attachment` sums over all available blocks in $U$, allowing zero degree. `Standard.regular_parent` sums a single clean attachment over a regular parent, giving at most $md\beta$ or $mdc$. |
| Scalar series and tails | [Series](Round2/Series.lean), [Tails](Round2/Tails.lean), [Overhead](Round2/Overhead.lean) | `side_orders`, `order_cancellation` and `list_mass` give factorial and finite-list identities. `all_heights` bounds the scalar iterations. Eventually the overhead is below 2 and twice `rhs` is at most $\delta$. The final proof uses the unordered forest estimate below for the actual embedding sum. |
| Rates and normalization | [Arithmetic](Round2/Arithmetic.lean), [Rates](Round2/Rates.lean), [Normalization](Round2/Normalization.lean), [Numeric](Round2/Numeric.lean), [Headroom](Round2/Headroom.lean) | The five fixed strict margins, `cert_fixed`, `cert_exists` and `cert_below` are proved. `intensity_limit` proves $2\binom{\lfloor N\rfloor-2}{k-2}/2^m\to x$ for each $x>0$, with the actual floor. `Standard.numeric` and `Standard.space` establish the scalar and pivot conditions eventually for the certified choices. |

## Choices that affect the proof obligations

* `Rule.intrinsic` in [Intrinsic.lean](Round2/Intrinsic.lean) is a local, hereditary variant of the good event. `Rule.Safe` excludes out-of-alphabet tags and ties, a dangerous block with too many free variables, and short raw explanations of the two forbidden types. `Rule.Clear` tests non-backtracking incidence walks of at most $2M_0+1$ block steps. The extraction uses `Safe`. The proof does not assume that this good event is equivalent to the manuscript's event. The checked bound on exceptions uses this specific stronger test.
* The support allowance is $2+(H+2M_0+2)m$. It also covers a tie between two variables. Actual alternatives at eligible links are added jointly to the old family after restriction. Missing alternatives are accounted for by the codegree times the size of the exposed set at each pivot.
* [ScaleBounds.lean](Round2/ScaleBounds.lean) reserves part of the count cap by switching to the large-family argument above $\lfloor n^2/(2m^{13})\rfloor$. The proof checks that $H$ more pivots then fit in the total cap, and $2H\le D$. The local mass bound is $3/m^9$. The induction uses $\varepsilon=\delta=m^{-40}$ and deletion exponent $2\delta$. The exact `Ratio` precedes `Delete` in [Induction.lean](Round2/Induction.lean).
* The pinned version of (7) is multiplied by the pin probability. The conditional measure is used for the exposed variables. The remaining product law is integrated before the sum over fixed supports. No post-selection independence or positive lower bound on joint avoidance enters this argument.
* The regularity condition in [Parent.lean](Round2/Parent.lean) is a bound on the **number of links** in $X$ that fail `Aux.cool`. It requires at most $2|X|/\sqrt{k}$ such links. In `regular_parent` the full cost is charged on those links. The uniform count of irregular blocks through each link is proved in `Standard.rare_eventually`.

## Checked exceptional sum

* [Unroll](Round2/Unroll.lean) and [TraceTests](Round2/TraceTests.lean) convert a raw explanation into a separated tree under scarcity and the walk test. The original record holds on the new support. On a minimal failed support the tree is a selected-test candidate or has at least two hits. [WalkSupport](Round2/WalkSupport.lean) uses a connected family with a deficit in its union size, allowing repeated blocks in the walk. [NullCases](Round2/NullCases.lean) excludes ties and invalid tags almost surely even under a pin.
* [Moment](Round2/Moment.lean) proves the conditional bound for a family $A$ with union $S$, namely $2^{|A|}((1+p)/2)^{|S\setminus W|}$ with $p$ the weight cutoff. [ManyTail](Round2/ManyTail.lean) uses a multiplier of four on each free position and proves the full many-free sum at most $9/m^{299}$ eventually. The multiple-hit case excludes the pin block by its missing pivot and uses (1).
* [WitnessSum](Round2/WitnessSum.lean) reindexes by the exact union, so no witness is charged twice over minimal supports. [Tilt](Round2/Tilt.lean) and [StepSum](Round2/StepSum.lean) remove a last block while retaining a hit. A deficit forces at least one attachment with two old positions. A multiplier $2^{k/4}/k^8$ on such attachments is absorbed by the codegree or the pinned overlap. [ClusterTail](Round2/ClusterTail.lean) uses a cubic logarithmic bound on the number of blocks to give $1/m^{299}$ for the connected linear families.
* [TwinGeometry](Round2/TwinGeometry.lean) counts the missing cross pairs exactly. [TwinBound](Round2/TwinBound.lean) proves (2) with $4(k+1)^2k^2\exp(2(\log k)^2)$ in units using $2^{1-m}$. [PairMass](Round2/PairMass.lean) orders pairs by the larger hit. [PairTail](Round2/PairTail.lean) proves the pair sum at most $1/m^{299}$ and the combined estimate `Standard.exception_bound`. These eventual bounds hold for every certified choice and both scenarios.

## Checked marked sum

### A uniform allowance for irregular blocks

Let $d=\binom{n-2}{k-2}$ and $D_0=\lfloor n/m^{10}\rfloor$. [Crowding](Round2/Crowding.lean) calls a vertex crowded if twice its degree in the set of old pivots $P$ exceeds $D_0$. The crowded set $C_0$ obeys $|C_0|(D_0+1)\le4|P|$, hence $|C_0|\le2n/m^3$ by the pivot cap. In a block through a given incoming edge $e$, the two endpoints of $e$ touch at most $2k\le2m/\sqrt k$ links for $k\ge9$. An irregular block must therefore contain a crowded vertex outside $e$. [Rare](Round2/Rare.lean) bounds their number uniformly by $|C_0|\binom{n-3}{k-3}\le(2/m^2)d$. Restriction to the available blocks in $U$ only decreases this count.

[BranchCaps](Round2/BranchCaps.lean) uses the slack in the rates to choose
$$
 a'=\tfrac12\bigl(z[\beta+c(e^a-1)]+a\bigr)<a,\qquad
 L=1+z[(2+e^{\alpha\tau})e^{a+v}+1],\qquad
 J=(2+e^{\alpha\tau})e^{2L}.
$$
The side-branch bounds are $a',v$ at regular parents and $L,L$ at unrestricted parents. `Cert.margin` chooses $\varepsilon>0$ small enough to absorb $\varepsilon J$ simultaneously in the clean, tagged and path estimates. By the uniform count, for large $k$ at most $\varepsilon d$ child options at each link need the larger bound. [BranchInputs](Round2/BranchInputs.lean) supplies the degree, arity, discount and rarity estimates in both exposure scenarios.

### Counting finite unordered forests

[Packet](Round2/Packet.lean) works with finite sets of pairs of a value and a nonnegative weight. `Pays` means that a row exists for that value with at least the requested weight. `Packet.cover` bounds the sum for distinct values by the total weight of all rows. [PacketOps](Round2/PacketOps.lean) enumerates unordered forests by subsets of the rows. For total mass $M$, the sum of products is at most $\prod_i(1+w_i)\le e^M$, or $e^M-1$ if the forest is nonempty. `forest_pay` chooses distinct rows for distinct child values. Each actual side child carries its incoming link, and sibling links are distinct. This gives the factorial saving directly. Ordering the children and cancelling the factorial is also justified separately in [Series](Round2/Series.lean).

[Catalog](Round2/Catalog.lean) builds finite families of clean and dirty side branches, contexts above a block and whole marked trees, truncated by a height bound. A clean branch has no tagged link, including the incoming link. The child forest is either empty or a nonempty clean forest. A dirty branch has a tagged incoming link with an arbitrary forest, or an untagged incoming link with at least one dirty child. The tagged weight is $1/R_{\rm tag}$ and the other weight is at most one. On the path the two weights sum to one. [CatalogBounds](Round2/CatalogBounds.lean), [CatalogSum](Round2/CatalogSum.lean) and [SideBound](Round2/SideBound.lean) prove the simultaneous bounds by induction. A clean nonleaf uses monotonicity in its arity and the allowed maximum $f$. At a regular parent the attachment averages are bounded by $\beta,c$. For arbitrary parents each attachment is bounded by $e^{\alpha\tau}$.

[PathBound](Round2/PathBound.lean) starts at the mark and follows parents back to the root. The identity $ze^{a+v}(1+P_*)=P_*$ bounds the path sum uniformly in the truncation. There are at most $m$ choices in $W$ and two mark colours. `Params.library_bound` gives total mass at most $2mP_*$ per test.

### Relating the count to each actual table

[Stamps](Round2/Stamps.lean) records the finite set of pairs of a block and its exact group acceptance event. In each test, distinct blocks make the size and rank sum recoverable. Equal signatures imply equal table keys. [Descendants](Round2/Descendants.lean) and [Pieces](Round2/Pieces.lean) partition the nodes, recover the groups and prove injectivity for the side children. [Fees](Round2/Fees.lean) extracts the realization, mark, active tags and precise criteria for the charged links from the actual table. [FeeSplit](Round2/FeeSplit.lean), [ForestCover](Round2/ForestCover.lean), [BranchCover](Round2/BranchCover.lean) and [PathCover](Round2/PathCover.lean) show that each actual tree of size $s$ occurs in the weighted family with at least
$$
 \mathrm{treeFee}=m\left(\frac{z}{md}\right)^s
   \prod_{i\ne0}\mathrm{attachmentCost}(i).
$$
The proof of `Params.Frame.library_pay` uses the actual discount on eligible links and the exact tag law along the path. The encoding may include unrealizable configurations, which only increase the upper bound.

[FeeScale](Round2/FeeScale.lean) proves the identity
$$
 3\,\mathrm{shapeCost}=\tfrac32\,\mathrm{penalty}\,\rho^s\,\mathrm{treeFee}.
$$
[TestSum](Round2/TestSum.lean) applies the injectivity argument separately for each test. For the terminal test, the penalty is bounded by $(1-p_{\rm free})^{m-f}\le m^{-50}$ eventually. For a repeated label the penalty is one and $s\ge h+1$. Summing over at most $R_{\rm tag}$ labels and the terminal test gives `Params.marked_bound_all`, and hence `Standard.marked_estimate`.

## Checking which lemmas the final proofs use

[Trace.lean](checks/Trace.lean) requires a kernel theorem at each of nine named conclusions, checks the reachable axioms for each one and checks that the key lemmas actually occur among its dependencies. The [matrix](audit/dependencies.tsv) has a row for each project declaration, including private and generated declarations. A 1 means that the column theorem reaches that declaration through its type or proof, including the column theorem itself. A 0 means the declaration is outside that dependency graph.

In particular all seven Ramsey conclusions reach `Tree.inclusion_A`, `Aux.inclusion_pool`, `fixed_support`, `exposure_7`, `large_family`, `cap_bound`, `simultaneous`, `Rule.ramsey`, `Edge.twin_bound`, `Standard.exception_bound`, `Params.Frame.library_pay`, `Standard.marked_estimate` and `intensity_limit`. The two fixed versions use `cert_fixed` and the parameterized versions use `cert_exists`. The liminf versions also reach `family_to_limit`. Both floor formulations reach `floor_bridge`. The two decimal enclosures have their own columns.

The matrix and the trace results below are from the first release, commit `91eeeb1`, for Lean 4.29.1. That version's `leanchecker` skips declarations marked unsafe or partial. The trace checks for either flag across every ancestor of all nine conclusions, including imports. It also requires the only such project declarations to be the three partial, compiler-generated `_unsafe_rec` helpers for `Params.path`, `Params.sides` and `iterate`. Their nine matrix entries are all zero. The logical definitions of `Params.path` and `Params.sides` are in the seven Ramsey proofs.
