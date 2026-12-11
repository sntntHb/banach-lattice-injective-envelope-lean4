# Resolution of Problem 4.5 (A. G. Kusraev) from Plichko & Popov (2012)

## 1. Problem Identification & Verbatim Statement

**Source:** A. M. Plichko and M. M. Popov, *Some open problems on Banach spaces*, *Matematychni Studii* **38** (2012), no. 2, 203–211 (open access).
**Problem:** Section 4, **Problem 4.5** (posed by A. G. Kusraev, pp. 206–207).
**Exclusions respected:** Strictly disjoint from Problem 1.1 (V. M. Kadets, James space 2-Daugavet norm) and Problem 3.1 (I. Krasikova, Maurey/narrow operators).

### Verbatim Definitions and Problem Statement (pp. 206–207)

> **Definition 4.1.** Let $1 \le \lambda \in \mathbb{R}$. A Banach lattice $X$ is called $\lambda$-injective if for every Banach lattice $Y$, every closed sublattice $`Y_0 \subset Y`$, and every positive linear operator $`T_0 : Y_0 \to X`$, there exists a positive linear extension $T : Y \to X$ of $`T_0`$ with $`\|T\| \le \lambda \|T_0\|`$. A $1$-injective Banach lattice is simply called *injective*.
>
> **Definition 4.5.** An *injective envelope* of a Banach lattice $X$ is a pair $({}^\varepsilon X, \iota)$ where ${}^\varepsilon X$ is an injective ($1$-injective) Banach lattice and $\iota : X \to {}^\varepsilon X$ is a lattice isometry (a linear, order- and lattice-preserving isometry) such that the only closed sublattice of ${}^\varepsilon X$ that is injective and contains $\iota(X)$ is ${}^\varepsilon X$ itself.
>
> **Problem 4.5 (A. G. Kusraev).** *Does every Banach lattice have an injective envelope?*

---

## 2. Main Result

**Answer:** **YES.** Every real Banach lattice $X$ possesses an injective envelope $(E, \iota)$ in the exact sense of Definition 4.5.

> **Theorem (`InjectiveEnvelopeBL.problem_4_5_every_banach_lattice_has_injective_envelope`).**
> For every real Banach lattice $X$, there exist a real Banach lattice $E$ and a lattice isometry $\iota : X \to E$ such that:
> 1. $E$ is $1$-injective (for every Banach lattice $Y$, closed sublattice $`Y_0 \subset Y`$, and positive linear operator $`T_0 : Y_0 \to E`$, there exists a positive linear extension $T : Y \to E$ with $`\|T\| \le \|T_0\|`$).
> 2. If $F \subset E$ is any closed sublattice containing $\iota(X)$ such that $F$ is $1$-injective, then $F = E$.

---

## 3. Literature Audit (2012–2026)

A systematic audit of the remaining problems in Plichko & Popov (2012) outside Problems 1.1 and 3.1 was conducted across Banach space and Banach lattice literature through December 2026:

- **Problem 2.1:** Excluded due to a late-2026 resolution claim.
- **Problem 7.3:** Resolved by M. Joiţa (2016, *U.P.B. Sci. Bull. Ser. A*).
- **Problem 8.4:** Known to fail for $`E = L_1`$ via Talagrand (1990).
- **Problem 4.5 (A. G. Kusraev):** While Lotz (1975) proved that dual AL-spaces are $1$-injective, Cartwright (1975) characterized finite-dimensional $1$-injective Banach lattices, Haydon (1977) studied injective Banach lattices, and Hamana (1979) constructed injective envelopes for operator systems and $C^*$-algebras (and Cohen 1964 / Isbell 1964 for Banach spaces), **no published proof or disproof of Problem 4.5 for general real Banach lattices** appears in the literature from 2012 through December 2026.

The key classical obstacle is that, unlike the Banach space setting (where every Banach space embeds isometrically into $`\ell_\infty(\Gamma)`$), a general Banach lattice does **not** lattice-isometrically embed into an AM-space $`\ell_\infty(\Gamma)`$ (for instance, $`\ell_2^2`$ has no lattice-isometric embedding into any $C(K)$ space because $`\|e_1 + e_2\|_2 = \sqrt{2} \ne 1 = \max(\|e_1\|_2, \|e_2\|_2)`$). Our proof resolves this obstacle by combining:
1. A canonical lattice-isometric embedding of any real Banach lattice $X$ into an $`\ell_\infty`$-direct sum of **dual AL-spaces** $`Z = \bigl(\bigoplus_{\varphi \in B_{X^*}^+} M_\varphi^\bigr)_{\ell_\infty}`$ (where $`M_\varphi \cong L_1(\varphi)^`$ is constructed directly as a Dedekind $\sigma$-complete AM-space with strong unit, bypassing Cauchy completion of $`L_1(\varphi)`$),
2. A completely self-contained, purely algebraic proof of **Lotz's $1$-injectivity theorem** for each $`M_\varphi^*`$ via the algebraic tensor product $`Y \otimes M_\varphi`$, Freudenthal spectral approximation on $`M_\varphi`$, and Hahn–Banach, and
3. A **topology-free** Hamana minimal projection construction on $Z$ using coordinatewise ultrafilter limits, Zorn's Lemma, Cesàro averaging for idempotence $`\varphi_0^2 = \varphi_0`$, and the induced lattice join $`u \vee_E v := \varphi_0(u \vee_Z v)`$ on $`E = \varphi_0(Z)`$.

---

## 4. Mathematical Proof Outline

### Step 1: Positive Norming Functionals and the Dedekind $\sigma$-Complete AM-Space $`M_\varphi`$
Let $X$ be a real Banach lattice, and let $`B_{X^}^+`$ be the set of positive contractive linear functionals $\varphi : X \to \mathbb{R}$ ($\varphi(x) \ge 0$ and $\varphi(x) \le \|x\|$ for all $x \ge 0$). By Hahn–Banach applied to the sublinear functional $p(y) = \|y^+\|$ on $X$, for every $x \in X$ there exists $`\varphi \in B_{X^}^+`$ such that $\varphi(|x|) = \|x\|$.

For each $`\varphi \in B_{X^*}^+`$, define

$$
M_\varphi := \bigl\{\, m : X \to \mathbb{R} \text{ linear} \;\big|\; \exists C \ge 0,\; \forall x \ge 0,\; |m(x)| \le C\,\varphi(x) \,\bigr\}
$$

with pointwise order on $X^+$, Riesz–Kantorovich join $`(m_1 \vee m_2)(x) = \sup\{m_1(u) + m_2(v) : u, v \ge 0,\; u + v = x\}`$ for $x \ge 0$, strong unit $e = \varphi$, and AM-norm $`\|m\|_\varphi = \inf\{C \ge 0 : \forall x \ge 0,\; |m(x)| \le C\,\varphi(x)\}`$. Then $`M_\varphi`$ is a Dedekind $\sigma$-complete AM-space with unit $e$ (canonically $`L_1(\varphi)^*`$).

### Step 2: Band Projections and Freudenthal Spectral Approximation on $`M_\varphi`$
For every $`0 \le u \in M_\varphi`$ and $`0 \le m \in M_\varphi`$, define the band projection $`P_u(m) := \sup_{n \in \mathbb{N}} (m \wedge n u)`$ (extended linearly to all $`m \in M_\varphi`$). Components of $e$ are elements $`c \in M_\varphi`$ with $0 \le c \le e$ and $c \wedge (e - c) = 0$. Using $`P_u`$, we prove:
- Every nonzero component $c$ supports a positive linear state $`\omega_c : M_\varphi \to \mathbb{R}`$ with $`\omega_c(e) = \omega_c(c) = 1`$ and $`\omega_c(m) = \omega_c(P_c m)`$ for all $`m \in M_\varphi`$.
- (**Freudenthal Approximation.**) For any finite list $`n_1, \dots, n_r \in M_\varphi`$ and $\varepsilon > 0$, there exists a finite list of pairwise disjoint components $`c_1, \dots, c_k`$ summing to $e$ such that on each $`c_i`$ and for each $`n_j`$, there is $`t_{i,j} \in \mathbb{R}`$ with $`t_{i,j} c_i \le P_{c_i}(n_j) \le (t_{i,j} + \varepsilon) c_i`$.

### Step 3: Dual AL-Space $`M_\varphi^*`$ and Evaluation Lattice Homomorphism
Let $`M_\varphi^`$ be the norm dual of $`M_\varphi`$ with dual order and Riesz–Kantorovich positive part $f^+(m) = \sup\{f(u) : 0 \le u \le m\}$ ($m \ge 0$). For every $`f \in M_\varphi^`$,

$$
\|f\| = |f|(e) = (f \vee (-f))(e),
$$

which immediately yields the Banach lattice norm monotonicity $|f| \le |g| \implies \|f\| \le \|g\|$.

Define the evaluation map $`\mathrm{ev}_\varphi : X \to M_\varphi^*`$ by $`\mathrm{ev}_\varphi(x)(m) := m(x)`$. Using Hahn–Banach on $q(y) = m(y^+)$ for $m \ge 0$, we prove $`(\mathrm{ev}_\varphi(x))^+ = \mathrm{ev}_\varphi(x^+)`$, so $`\mathrm{ev}_\varphi`$ is a lattice homomorphism with $`\|\mathrm{ev}_\varphi(x)\| = |\mathrm{ev}_\varphi(x)|(e) = \mathrm{ev}_\varphi(|x|)(e) = \varphi(|x|)`$.

### Step 4: Purely Algebraic Proof of Lotz's $1$-Injectivity Theorem for $`M_\varphi^*`$
Let $Y$ be a Banach lattice, $`Y_0 \subset Y`$ a closed sublattice, and $`T_0 : Y_0 \to M_\varphi^*`$ a positive linear operator. If $`\|T_0\| = 0`$, the zero operator extends $`T_0`$. Otherwise, normalize to $`\|T_0\| = 1`$.

Form the algebraic tensor product $`Y \otimes M_\varphi`$ as the quotient of $`\mathrm{List}(Y \times M_\varphi)`$ modulo equality under all bilinear forms $`Y \times M_\varphi \to \mathbb{R}`$, let $`C \subset Y \otimes M_\varphi`$ be the cone generated by positive pure tensors $y \otimes m$ ($y \ge 0$, $m \ge 0$), and define the sublinear functional

$$
p(t) := \inf\{\,\|y\|_Y : y \ge 0,\; y \otimes e - t \in C\,\}.
$$

For any $`u_0 = \sum_{j=1}^r z_j \otimes n_j \in Y_0 \otimes M_\varphi`$ and $y \ge 0$ with $`y \otimes e - u_0 \in C`$, applying Freudenthal approximation to $`(n_1, \dots, n_r)`$ at tolerance $\varepsilon > 0$ yields components $`c_1, \dots, c_k`$ summing to $e$. For each nonzero $`c_i`$, contracting $`y \otimes e - u_0 \in C`$ with the state $`\omega_{c_i}`$ gives $`v_{c_i} := \sum_j \omega_{c_i}(n_j) z_j \le y`$ in $Y$. Letting $`v_0 := (\bigvee_i v_{c_i})^+ \in Y_0`$, we obtain $`0 \le v_0 \le y`$, $`\|v_0\| \le \|y\|`$, and

$$
\sum_{j=1}^r (T_0 z_j)(n_j) \le (T_0 v_0)(e) + \varepsilon \sum_{j=1}^r (T_0 |z_j|)(e) \le \|y\|_Y + \varepsilon \sum_{j=1}^r \|z_j\|_Y.
$$

Letting $\varepsilon \to 0^+$ yields $`\sum_j (T_0 z_j)(n_j) \le p(u_0)`$ (which also establishes well-definedness of $`T_0`$ on the image of $`Y_0 \otimes M_\varphi`$ inside $`Y \otimes M_\varphi`$). Hahn–Banach extends this functional to a linear $`B : Y \otimes M_\varphi \to \mathbb{R}`$ with $B \le p$, and setting $(Ty)(m) := B(y \otimes m)$ gives a positive extension $`T : Y \to M_\varphi^*`$ of $`T_0`$ with $\|T\| \le 1$.

### Step 5: Ambient $1$-Injective Space $Z$ and Lattice-Isometric Embedding
Define the $`\ell_\infty`$-direct sum

$$
Z := \Bigl(\bigoplus_{\varphi \in B_{X^*}^+} M_\varphi^*\Bigr)_{\ell_\infty}, \qquad \|z\|_Z := \sup_{\varphi \in B_{X^*}^+} \|z_\varphi\|.
$$

- The map $`\iota_Z : X \to Z`$, $`(\iota_Z x)_\varphi := \mathrm{ev}_\varphi(x)`$, is a lattice isometry because $`\|\iota_Z x\|_Z = \sup_{\varphi \in B_{X^*}^+} \varphi(|x|) = \|x\|_X`$.
- $Z$ is $1$-injective by extending positive operators coordinatewise via Lotz's theorem on each $`M_\varphi^*`$.

### Step 6: Ultrafilter Minimal Projection, Cesàro Idempotence, and the Injective Envelope $E$
Let $`\mathcal{M}_X(Z)`$ be the set of positive contractive endomorphisms $\psi : Z \to Z$ fixing $`\iota_Z(X)`$, preordered by $`\psi_1 \preceq \psi_2 \iff \forall z \in Z,\; \|\psi_2 z\|_Z \le \|\psi_1 z\|_Z`$.
- **Upper bounds for chains (zero topology):** For any nonempty chain $`\mathcal{C} \subset \mathcal{M}_X(Z)`$, take an ultrafilter $\mathcal{U}$ on $\mathcal{C}$ extending the tail filter $`\{ \{\psi \in \mathcal{C} : \psi_0 \preceq \psi\} : \psi_0 \in \mathcal{C}\}`$, and define $`(\psi_\infty z)_\varphi(m) := \lim_{\psi \to \mathcal{U}} (\psi z)_\varphi(m)`$. By basic ultrafilter limit properties, $`\psi_\infty \in \mathcal{M}_X(Z)`$ and $`\psi_0 \preceq \psi_\infty`$ for every $`\psi_0 \in \mathcal{C}`$.
- **Minimal $X$-map $`\varphi_0`$:** Zorn's Lemma yields a maximal $`\varphi_0 \in \mathcal{M}_X(Z)`$: if $`\psi \in \mathcal{M}_X(Z)`$ satisfies $`\|\psi z\|_Z \le \|\varphi_0 z\|_Z`$ for all $z$, then $`\|\varphi_0 z\|_Z \le \|\psi z\|_Z`$ for all $z$.
- **Idempotence $`\varphi_0^2 = \varphi_0`$:** For each $n \ge 0$, the Cesàro average $`\psi_n := \frac{1}{n+1}\sum_{k=0}^n \varphi_0^{k+1}`$ lies in $`\mathcal{M}_X(Z)`$ and satisfies $`\|\psi_n z\|_Z \le \|\varphi_0 z\|_Z`$. By minimality of $`\varphi_0`$ applied to $`z - \varphi_0 z`$ and telescoping $`\sum_{k=0}^n \varphi_0^{k+1}(z - \varphi_0 z) = \varphi_0 z - \varphi_0^{n+2} z`$, we get $`\|\varphi_0 z - \varphi_0^2 z\|_Z \le \frac{2}{n+1}\|z\|_Z \to 0`$, hence $`\varphi_0^2 = \varphi_0`$.
- **Injective envelope $`E = \varphi_0(Z)`$:** Equip $`E = \{z \in Z : \varphi_0 z = z\}`$ with the induced linear structure, order, and norm from $Z$, and the lattice join $`u \vee_E v := \varphi_0(u \vee_Z v)`$. Then:
  - $E$ is a Banach lattice (since $`|u|_Z \le |u|_E = \varphi_0(|u|_Z)`$ and $`\|\varphi_0\| \le 1`$ give $`\|u\|_Z = \||u|_E\|_Z`$),
  - $\iota : X \to E$, $`\iota(x) := \iota_Z(x)`$, is a lattice isometry (since $`\varphi_0`$ fixes $`\iota_Z(X)`$),
  - $E$ is $1$-injective (compose extensions into $Z$ with the positive contractive projection $`\varphi_0 : Z \to E`$),
  - **Minimality (Definition 4.5):** If $F \subset E$ is a $1$-injective closed sublattice containing $\iota(X)$, then $`\mathrm{id}_F`$ extends to a positive contractive projection $Q : E \to F$. The map $`\eta := Q \circ \varphi_0 \in \mathcal{M}_X(Z)`$ satisfies $`\|\eta z\|_Z \le \|\varphi_0 z\|_Z`$, so $`\|\varphi_0 z\|_Z \le \|\eta z\|_Z`$ for all $z$. Applying this to $w := u - Q(u) \in E$ (where $Q(w) = 0$) gives $`\|w\|_Z \le \|Q(w)\|_Z = 0`$, hence $u = Q(u) \in F$.

---

## 5. Formalization in Pure Lean 4 (`v4.36.0`)

The complete proof is formalized from first principles in a single standalone file [`InjectiveEnvelopeBanachLattice.lean`](InjectiveEnvelopeBanachLattice.lean) (~10,335 lines, `Init`-only, zero external imports, zero custom axioms).

| Section | Contents | Key Declarations |
| :--- | :--- | :--- |
| 1 | Exact rational field | `RatQ` (ordered field) |
| 2 | Dedekind-cut real numbers | `Real`, `Real.sSup`, `Real.sInf`, `Real.exists_nat_gt` |
| 3 | Zorn's Lemma for preorders | `zorn_preorder` |
| 4 | Filters, ultrafilters, ultrafilter limits | `Filter`, `ultrafilter_extends`, `ulim`, `ulim_add`, `ulim_smul`, `ulim_const` |
| 5 | Hahn–Banach extension theorem | `RealVecSpace`, `Sublinear`, `hahn_banach` |
| 6 | Banach lattices & Kusraev's definitions | `BanachLattice`, `PositiveOp`, `ClosedSublattice`, `LatticeIsometry`, `IsLambdaInjective`, `IsInjective`, `IsInjectiveEnvelope` |
| 7A | Positive norming functionals & AM-space $`M_\varphi`$ | `PosNormFunc`, `exists_posNormFunc_eq_norm`, `AMSpaceElem`, `amSpaceBL` |
| 7B | Band projections, states & Freudenthal | `bandProj`, `exists_state_on_comp`, `freudenthal_single`, `freudenthal_approx` |
| 7C | Dual AL-space $`M_\varphi^*`$, evaluation & Lotz | `DualALElem`, `dualALSpaceBL`, `evalEmbed`, `AlgTensor`, `dualAL_isInjective` |
| 8 | Ambient $Z$, minimal projection & Problem 4.5 | `AmbientDualSpace`, `ambientBL`, `embedX`, `ambient_isInjective`, `exists_minimal_XMap`, `minimal_XMap_idempotent`, `envelopeBL`, **`problem_4_5_every_banach_lattice_has_injective_envelope`** |

### Verification Commands

1. **Lean 4 kernel & axiom check:**
   ```bash
   elan run leanprover/lean4:v4.36.0 lean InjectiveEnvelopeBanachLattice.lean
   ```
   Expected output (exit code `0`, zero warnings):
   ```text
   'InjectiveEnvelopeBL.problem_4_5_every_banach_lattice_has_injective_envelope' depends on axioms: [propext,
    choice,
    Quot.sound]
   ```

2. **Independent Python verification & hygiene suite:**
   ```bash
   python verify_all.py
   ```
   Verifies source hygiene, Lean 4 compilation, exact standard axiom list, and finite-dimensional numerical checks (Choi–Effros/Hamana positive-projection lattice structure, $`\ell_2^2 \hookrightarrow C(K, \ell_1^2)`$ dual-AL embedding, and Cesàro idempotence).
