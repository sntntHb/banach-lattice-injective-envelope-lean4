/-!
# Injective Envelopes of Real Banach Lattices

Resolution of **Problem 4.5** (A. G. Kusraev) from
A. M. Plichko and M. M. Popov, *Some open problems on Banach spaces*,
*Matematychni Studii* **38** (2012), no. 2, 203–211.

**Problem 4.5 (A. G. Kusraev).** *Does every Banach lattice have an injective envelope?*

**Answer:** **YES.** Every real Banach lattice `X` has a 1-injective envelope `(E, ι)` in the
exact sense of Definition 4.5: `E` is a 1-injective Banach lattice, `ι : X → E` is a lattice
isometry, and the only 1-injective sublattice of `E` containing `ι(X)` is `E` itself. Moreover,
`(E, ι)` is rigid (the only positive contractive endomorphism of `E` fixing `ι(X)` is `id_E`).

This file is completely self-contained in pure Lean 4 (`Init`-only, zero external imports,
zero custom axioms).
-/

set_option autoImplicit false

open Classical

namespace InjectiveEnvelopeBL

-- ============================================================================
-- SECTION 1: RATIONAL NUMBERS
-- ============================================================================

structure RatPair where
  num : Int
  den : Int
  den_pos : 0 < den

def ratEquiv (a b : RatPair) : Prop :=
  a.num * b.den = b.num * a.den

theorem ratEquiv_refl (a : RatPair) : ratEquiv a a := rfl

theorem ratEquiv_symm {a b : RatPair} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem ratEquiv_trans {a b c : RatPair} (h1 : ratEquiv a b) (h2 : ratEquiv b c) :
    ratEquiv a c := by
  unfold ratEquiv at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by
          rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by
          rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

def ratSetoid : Setoid RatPair where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

abbrev RatQ : Type := Quotient ratSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by omega)

def ofNat (n : Nat) : RatQ := ofInt (Int.ofNat n)

instance (n : Nat) : OfNat RatQ n where ofNat := ofNat n

theorem mk_eq {a b : RatPair} :
    (Quotient.mk ratSetoid a : RatQ) = Quotient.mk ratSetoid b ↔ a.num * b.den = b.num * a.den :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def addPair (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negPair (a : RatPair) : RatPair :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulPair (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def lePair (a b : RatPair) : Prop :=
  a.num * b.den ≤ b.num * a.den

def ltPair (a b : RatPair) : Prop :=
  a.num * b.den < b.num * a.den

private theorem int_mul_cancel_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y :=
  Int.eq_of_mul_eq_mul_right (by omega) h

private theorem int_le_of_mul_le_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) :
    x ≤ y := by
  exact Classical.byContradiction fun hlt => by
    have h1 : y < x := by omega
    have h2 : y * c < x * c := Int.mul_lt_mul_of_pos_right h1 hc
    omega

private theorem int_lt_of_mul_lt_mul_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) :
    x < y := by
  exact Classical.byContradiction fun hle => by
    have h1 : y ≤ x := by omega
    have h2 : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (addPair a b)) <| by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den) =
         (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den)
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    rw [Int.add_mul, Int.add_mul]
    have t1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
    have t2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
    rw [t1, t2]

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (negPair a)) <| by
    intro a b h
    apply Quotient.sound
    show (-a.num) * b.den = (-b.num) * a.den
    change a.num * b.den = b.num * a.den at h
    rw [Int.neg_mul, Int.neg_mul, h]

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (mulPair a b)) <| by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show (a₁.num * b₁.num) * (a₂.den * b₂.den) = (a₂.num * b₂.num) * (a₁.den * b₁.den)
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
          simp only [Int.mul_assoc]; congr 1
          rw [← Int.mul_assoc b₁.num a₂.den b₂.den, Int.mul_comm b₁.num a₂.den, Int.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
      _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
          simp only [Int.mul_assoc]; congr 1
          rw [← Int.mul_assoc a₁.den b₂.num b₁.den, Int.mul_comm a₁.den b₂.num, Int.mul_assoc]

def sub (x y : RatQ) : RatQ := add x (neg y)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ lePair <| by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    unfold lePair
    change a₁.num * a₂.den = a₂.num * a₁.den at ha
    change b₁.num * b₂.den = b₂.num * b₁.den at hb
    have hpos1 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.den_pos b₁.den_pos
    have hpos2 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.den_pos b₂.den_pos
    constructor
    · intro h
      apply int_le_of_mul_le_mul_pos hpos1
      have h1 : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
        calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
            = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by ac_rfl
          _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha]
          _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
      have h2 : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
            = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by ac_rfl
          _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb]
          _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right h (by omega)
    · intro h
      apply int_le_of_mul_le_mul_pos hpos2
      have h1 : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
          _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
      have h2 : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
          _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right h (by omega)

def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem lt_iff_ltPair (a b : RatPair) :
    (Quotient.mk ratSetoid a : RatQ) < (Quotient.mk ratSetoid b : RatQ) ↔ a.num * b.den < b.num * a.den := by
  constructor
  · rintro ⟨hle, hne⟩
    have h1 : a.num * b.den ≤ b.num * a.den := hle
    have h2 : a.num * b.den ≠ b.num * a.den := fun heq => hne (Quotient.sound heq)
    omega
  · intro hlt
    exact ⟨Int.le_of_lt hlt, fun heq => by
      have := (mk_eq).mp heq; omega⟩

theorem le_refl (x : RatQ) : x ≤ x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)) h1 h2

theorem le_trans {x y z : RatQ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    show a.num * c.den ≤ c.num * a.den
    apply int_le_of_mul_le_mul_pos b.den_pos
    have t1 : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    have t2 : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    have t3 : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
      rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
    have step1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (by have := c.den_pos; omega)
    have step2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (by have := a.den_pos; omega)
    omega) h1 h2

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y fun a b => by
    show a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den
    omega

theorem lt_of_lt_of_le {x y z : RatQ} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {x y z : RatQ} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_trans {x y z : RatQ} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

theorem not_lt_of_ge {x y : RatQ} (h : y ≤ x) : ¬(x < y) :=
  fun hlt => hlt.2 (le_antisymm hlt.1 h)

theorem lt_or_ge (x y : RatQ) : x < y ∨ y ≤ x := by
  rcases le_total x y with h | h
  · by_cases heq : x = y
    · exact Or.inr (heq ▸ le_refl x)
    · exact Or.inl ⟨h, heq⟩
  · exact Or.inr h

theorem add_comm (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound <| by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc (x y z : RatQ) : x + y + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound <| by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
    rw [Int.mul_assoc a.den b.den c.den]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm c.num (a.den * b.den), Int.mul_assoc, Int.mul_comm a.den (b.den * c.num),
        ← Int.mul_assoc]
    have h1 : b.num * (a.den * c.den) = b.num * (c.den * a.den) := by rw [Int.mul_comm a.den c.den]
    have h2 : c.num * b.den * a.den = b.den * c.num * a.den := by rw [Int.mul_comm c.num b.den]
    rw [h1, ← h2, Int.add_assoc]

theorem zero_add (x : RatQ) : 0 + x = x :=
  Quotient.inductionOn x fun a => Quotient.sound <| by
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    simp

theorem add_zero (x : RatQ) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_left_neg (x : RatQ) : -x + x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound <| by
    show ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg]; simp

theorem add_right_neg (x : RatQ) : x + (-x) = 0 := by rw [add_comm, add_left_neg]

theorem neg_neg (x : RatQ) : -(-x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound <| by
    show (-(-a.num)) * a.den = a.num * a.den
    rw [Int.neg_neg]

theorem mul_comm (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound <| by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem mul_assoc (x y z : RatQ) : x * y * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound <| by
    show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
    rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem one_mul (x : RatQ) : 1 * x = x :=
  Quotient.inductionOn x fun a => Quotient.sound <| by
    show (1 * a.num) * a.den = a.num * (1 * a.den)
    simp

theorem mul_one (x : RatQ) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound <| by
    show (0 * a.num) * 1 = 0 * (1 * a.den)
    simp

theorem mul_zero (x : RatQ) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound <| by
    show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
         (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z :=
  Quotient.inductionOn₃ x y z (fun a b c h => by
    show (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
         (b.num * c.den + c.num * b.den) * (a.den * c.den)
    rw [Int.add_mul, Int.add_mul]
    have h1 : (a.num * c.den) * (b.den * c.den) ≤ (b.num * c.den) * (a.den * c.den) := by
      have t1 : (a.num * c.den) * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by
        simp only [Int.mul_assoc]; congr 1
        rw [← Int.mul_assoc c.den b.den c.den, Int.mul_comm c.den b.den, Int.mul_assoc]
      have t2 : (b.num * c.den) * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by
        simp only [Int.mul_assoc]; congr 1
        rw [← Int.mul_assoc c.den a.den c.den, Int.mul_comm c.den a.den, Int.mul_assoc]
      rw [t1, t2]
      exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have h2 : (c.num * a.den) * (b.den * c.den) = (c.num * b.den) * (a.den * c.den) := by
      simp only [Int.mul_assoc]; congr 1
      rw [← Int.mul_assoc a.den b.den c.den, Int.mul_comm a.den b.den, Int.mul_assoc]
    omega) h

theorem add_lt_add_right {x y : RatQ} (h : x < y) (z : RatQ) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, fun heq => h.2 ?_⟩
  have := congrArg (· + (-z)) heq
  simpa [add_assoc, add_right_neg, add_zero] using this

theorem add_lt_add_left {x y : RatQ} (h : x < y) (z : RatQ) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem add_lt_add {a b c d : RatQ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_lt_neg {x y : RatQ} (h : x < y) : -y < -x := by
  have := add_lt_add_left (add_lt_add_right h (-x)) (-y)
  rwa [add_right_neg, add_zero, ← add_assoc, add_left_neg, zero_add] at this

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  rcases lt_or_ge x y with hlt | hge
  · exact (neg_lt_neg hlt).1
  · rw [le_antisymm h hge]; exact le_refl _

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Quotient.inductionOn₂ x y (fun a b hx hy => by
    have ha' := (lt_iff_ltPair ⟨0, 1, by omega⟩ a).mp hx
    have hb' := (lt_iff_ltPair ⟨0, 1, by omega⟩ b).mp hy
    apply (lt_iff_ltPair ⟨0, 1, by omega⟩ (mulPair a b)).mpr
    show 0 * (a.den * b.den) < (a.num * b.num) * 1
    have ha : 0 < a.num := by simp at ha'; exact ha'
    have hb : 0 < b.num := by simp at hb'; exact hb'
    simp; exact Int.mul_pos ha hb) hx hy

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Quotient.inductionOn₂ x y (fun a b hx hy => by
    show 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
    have ha : 0 ≤ a.num := by change 0 * a.den ≤ a.num * 1 at hx; simp at hx; exact hx
    have hb : 0 ≤ b.num := by change 0 * b.den ≤ b.num * 1 at hy; simp at hy; exact hy
    simp; exact Int.mul_nonneg ha hb) hx hy

theorem mul_lt_mul_of_pos_right {x y z : RatQ} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  have hdiff : 0 < y + (-x) := by
    have := add_lt_add_right h (-x); rwa [add_right_neg] at this
  have hprod : 0 < (y + (-x)) * z := mul_pos hdiff hz
  rw [right_distrib] at hprod
  have hneg : (-x) * z = -(x * z) := by
    have : x * z + (-x) * z = 0 := by rw [← right_distrib, add_right_neg, zero_mul]
    have := congrArg (-(x * z) + ·) this
    simpa [← add_assoc, add_left_neg, zero_add, add_zero] using this
  rw [hneg] at hprod
  have := add_lt_add_right hprod (x * z)
  simpa [zero_add, add_assoc, add_left_neg, add_zero] using this

theorem mul_lt_mul_of_pos_left {x y z : RatQ} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

def inv (x : RatQ) : RatQ :=
  Quotient.lift (fun a =>
    if h : 0 < a.num then mk a.den a.num h
    else if h2 : a.num < 0 then mk (-a.den) (-a.num) (by omega)
    else 0) (by
    intro a b hab
    change a.num * b.den = b.num * a.den at hab
    have ha_pos := a.den_pos; have hb_pos := b.den_pos
    split
    · rename_i h1
      have h1b : 0 < b.num := by
        have : 0 < a.num * b.den := Int.mul_pos h1 hb_pos
        rw [hab] at this
        exact Classical.byContradiction fun hc => by
          have : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [dite_eq_left h1b]
      apply Quotient.sound
      show a.den * b.num = b.den * a.num
      rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab]
    · rename_i h1
      split
      · rename_i h2
        have h2b : b.num < 0 := by
          have : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos h2 hb_pos
          rw [hab] at this
          exact Classical.byContradiction fun hc => by
            have : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
            omega
        have h1b : ¬(0 < b.num) := by omega
        simp only [dite_eq_right h1b, dite_eq_left h2b]
        apply Quotient.sound
        show (-a.den) * (-b.num) = (-b.den) * (-a.num)
        rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, hab]
      · rename_i h2
        have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0] at hab; simp at hab
          exact (Int.mul_eq_zero.mp hab.symm).resolve_right (by omega)
        simp only [hb0]; rfl) x

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 :=
  Quotient.inductionOn x (fun a hx => by
    have ha : a.num ≠ 0 := fun h0 => hx (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0]))
    change mul (Quotient.mk ratSetoid a) (if h : 0 < a.num then mk a.den a.num h
      else if h2 : a.num < 0 then mk (-a.den) (-a.num) (by omega) else 0) = 1
    split
    · rename_i h1
      apply Quotient.sound
      show (a.num * a.den) * 1 = 1 * (a.den * a.num)
      simp [Int.mul_comm]
    · rename_i h1
      have h2 : a.num < 0 := by omega
      simp only [dite_eq_left h2]
      apply Quotient.sound
      show (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num))
      simp [Int.mul_neg, Int.mul_comm]) hx

theorem zero_lt_one : (0 : RatQ) < 1 :=
  (lt_iff_ltPair ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩).mpr (by decide)

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x :=
  Classical.byContradiction fun hle => by
    rcases lt_or_ge 0 (inv x) with h | h
    · exact hle h
    · have h1 : x * inv x ≤ 0 := by
        have : 0 ≤ x * (-inv x) := mul_nonneg hx.1 (by
          have := neg_le_neg h; simpa [show -(0 : RatQ) = 0 from rfl] using this)
        have hneg : x * (-inv x) = -(x * inv x) := by
          have : x * inv x + x * (-inv x) = 0 := by rw [← left_distrib, add_right_neg, mul_zero]
          have := congrArg (-(x * inv x) + ·) this
          simpa [← add_assoc, add_left_neg, zero_add, add_zero] using this
        rw [hneg] at this
        have := neg_le_neg this; simpa [neg_neg, show -(0 : RatQ) = 0 from rfl] using this
      rw [mul_inv_cancel (Ne.symm hx.2)] at h1
      exact not_lt_of_ge h1 zero_lt_one

theorem two_eq_one_add_one : (2 : RatQ) = 1 + 1 :=
  Quotient.sound (by show (2 : Int) * (1 * 1) = (1 * 1 + 1 * 1) * 1; decide)

theorem zero_lt_two : (0 : RatQ) < 2 :=
  (lt_iff_ltPair ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩).mpr (by decide)

theorem dense {a b : RatQ} (h : a < b) : ∃ c : RatQ, a < c ∧ c < b := by
  let two : RatQ := 2
  have h2 : (0 : RatQ) < two := zero_lt_two
  let half : RatQ := inv two
  have hhalf : 0 < half := inv_pos h2
  refine ⟨(a + b) * half, ?_, ?_⟩
  · have h1 : a + a < a + b := add_lt_add_left h a
    have h2' : (a + a) * half < (a + b) * half := mul_lt_mul_of_pos_right h1 hhalf
    have heq : (a + a) * half = a := by
      have : a + a = a * two := by
        rw [show two = 1 + 1 from two_eq_one_add_one, left_distrib, mul_one]
      rw [this, mul_assoc, mul_inv_cancel (Ne.symm h2.2), mul_one]
    rwa [heq] at h2'
  · have h1 : a + b < b + b := add_lt_add_right h b
    have h2' : (a + b) * half < (b + b) * half := mul_lt_mul_of_pos_right h1 hhalf
    have heq : (b + b) * half = b := by
      have : b + b = b * two := by
        rw [show two = 1 + 1 from two_eq_one_add_one, left_distrib, mul_one]
      rw [this, mul_assoc, mul_inv_cancel (Ne.symm h2.2), mul_one]
    rwa [heq] at h2'

theorem exists_nat_gt (q : RatQ) : ∃ n : Nat, q < ofNat n :=
  Quotient.inductionOn q fun a => by
    refine ⟨a.num.natAbs + 1, ?_⟩
    apply (lt_iff_ltPair a ⟨Int.ofNat (a.num.natAbs + 1), 1, by omega⟩).mpr
    show a.num * 1 < Int.ofNat (a.num.natAbs + 1) * a.den
    have hd : 1 ≤ a.den := by have := a.den_pos; omega
    have h1 : a.num < ((a.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * a.den :=
      Int.mul_le_mul_of_nonneg_left hd (by omega)
    change a.num * 1 < ((a.num.natAbs + 1 : Nat) : Int) * a.den
    omega

end RatQ

-- ============================================================================
-- SECTION 2: REAL NUMBERS VIA DEDEKIND CUTS
-- ============================================================================

structure Real where
  cut : RatQ → Prop
  nonempty : ∃ q, cut q
  proper : ∃ q, ¬cut q
  lower : ∀ {p q}, p < q → cut q → cut p
  open_up : ∀ {p}, cut p → ∃ q, p < q ∧ cut q

namespace Real

@[ext]
theorem ext {x y : Real} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

def ofRat (r : RatQ) : Real where
  cut q := q < r
  nonempty := ⟨r + (-1), by
    have := RatQ.add_lt_add_left (RatQ.neg_lt_neg RatQ.zero_lt_one) r
    simpa [RatQ.add_zero, show -(0 : RatQ) = 0 from rfl] using this⟩
  proper := ⟨r, fun h => h.2 rfl⟩
  lower h1 h2 := RatQ.lt_trans h1 h2
  open_up h := RatQ.dense h

def ofNat (n : Nat) : Real := ofRat (RatQ.ofNat n)

instance (n : Nat) : OfNat Real n where ofNat := ofNat n

def le (x y : Real) : Prop := ∀ q, x.cut q → y.cut q

def lt (x y : Real) : Prop := le x y ∧ x ≠ y

instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem le_refl (x : Real) : x ≤ x := fun _ h => h

theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext fun q => ⟨h1 q, h2 q⟩

theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  fun q hq => h2 q (h1 q hq)

instance : Trans (· ≤ · : Real → Real → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem lt_iff_exists_rat {x y : Real} : x < y ↔ ∃ q, y.cut q ∧ ¬x.cut q := by
  constructor
  · rintro ⟨hle, hne⟩
    exact Classical.byContradiction fun hall => by
      apply hne
      apply ext; intro q
      exact ⟨hle q, fun hy => Classical.byContradiction fun hx => hall ⟨q, hy, hx⟩⟩
  · rintro ⟨q, hy, hx⟩
    refine ⟨fun r hr => ?_, fun heq => hx (heq ▸ hy)⟩
    rcases RatQ.lt_or_ge r q with hlt | hge
    · exact y.lower hlt hy
    · exfalso
      rcases RatQ.lt_or_ge q r with hlt' | hge'
      · exact hx (x.lower hlt' hr)
      · exact hx (RatQ.le_antisymm hge hge' ▸ hr)

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    have hex : ∃ q, x.cut q ∧ ¬y.cut q :=
      Classical.byContradiction fun hall => h fun q hq =>
        Classical.byContradiction fun hny => hall ⟨q, hq, hny⟩
    exact (lt_iff_exists_rat.mpr hex).1

theorem lt_or_ge (x y : Real) : x < y ∨ y ≤ x := by
  rcases le_total x y with h | h
  · by_cases heq : x = y
    · exact Or.inr (heq ▸ le_refl x)
    · exact Or.inl ⟨h, heq⟩
  · exact Or.inr h

theorem not_lt_of_ge {x y : Real} (h : y ≤ x) : ¬(x < y) :=
  fun hlt => hlt.2 (le_antisymm hlt.1 h)

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

theorem cut_lt_not_cut {x : Real} {p q : RatQ} (hp : x.cut p) (hq : ¬x.cut q) : p < q := by
  rcases RatQ.lt_or_ge p q with h | h
  · exact h
  · exfalso
    rcases RatQ.lt_or_ge q p with hlt | hge
    · exact hq (x.lower hlt hp)
    · exact hq (RatQ.le_antisymm h hge ▸ hp)

-- Dedekind completeness (sSup)
def sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : Real where
  cut q := ∃ x, S x ∧ x.cut q
  nonempty := by
    rcases hne with ⟨x, hx⟩
    rcases x.nonempty with ⟨q, hq⟩
    exact ⟨q, x, hx, hq⟩
  proper := by
    rcases hbdd with ⟨M, hM⟩
    rcases M.proper with ⟨q, hq⟩
    exact ⟨q, fun ⟨x, hx, hxq⟩ => hq (hM x hx q hxq)⟩
  lower hlt := fun ⟨x, hx, hxq⟩ => ⟨x, hx, x.lower hlt hxq⟩
  open_up := fun ⟨x, hx, hxp⟩ => by
    rcases x.open_up hxp with ⟨q, hpq, hxq⟩
    exact ⟨q, hpq, x, hx, hxq⟩

theorem le_sSup {S : Real → Prop} {hne hbdd} {x : Real} (hx : S x) :
    x ≤ sSup S hne hbdd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem sSup_le {S : Real → Prop} {hne hbdd} {M : Real} (hM : ∀ x, S x → x ≤ M) :
    sSup S hne hbdd ≤ M :=
  fun _ ⟨x, hx, hxq⟩ => hM x hx _ hxq

-- Addition
def add (x y : Real) : Real where
  cut q := ∃ a b, x.cut a ∧ y.cut b ∧ q = a + b
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  proper := by
    rcases x.proper with ⟨a, ha⟩
    rcases y.proper with ⟨b, hb⟩
    refine ⟨a + b, fun ⟨a', b', ha', hb', heq⟩ => ?_⟩
    have h1 : a' < a := cut_lt_not_cut ha' ha
    have h2 : b' < b := cut_lt_not_cut hb' hb
    have h3 : a' + b' < a + b := RatQ.add_lt_add h1 h2
    exact h3.2 heq.symm
  lower {p q} hpq := fun ⟨a, b, ha, hb, heq⟩ => by
    refine ⟨p + (-b), b, ?_, hb, by rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]⟩
    have : p + (-b) < a := by
      have h1 := RatQ.add_lt_add_right (heq ▸ hpq) (-b)
      simpa [RatQ.add_assoc, RatQ.add_right_neg, RatQ.add_zero] using h1
    exact x.lower this ha
  open_up := fun ⟨a, b, ha, hb, heq⟩ => by
    rcases x.open_up ha with ⟨a', haa', ha'⟩
    refine ⟨a' + b, ?_, a', b, ha', hb, rfl⟩
    rw [heq]; exact RatQ.add_lt_add_right haa' b

-- Negation
def neg (x : Real) : Real where
  cut q := ∃ r, q < r ∧ ¬x.cut (-r)
  nonempty := by
    rcases x.proper with ⟨a, ha⟩
    refine ⟨-a + (-1), -a, ?_, by rwa [RatQ.neg_neg]⟩
    have := RatQ.add_lt_add_left (RatQ.neg_lt_neg RatQ.zero_lt_one) (-a)
    simpa [RatQ.add_zero, show -(0 : RatQ) = 0 from rfl] using this
  proper := by
    rcases x.nonempty with ⟨a, ha⟩
    refine ⟨-a, fun ⟨r, har, hnr⟩ => ?_⟩
    have : -r < a := by
      have := RatQ.neg_lt_neg har; rwa [RatQ.neg_neg] at this
    exact hnr (x.lower this ha)
  lower hpq := fun ⟨r, hqr, hnr⟩ => ⟨r, RatQ.lt_trans hpq hqr, hnr⟩
  open_up := fun ⟨r, hpr, hnr⟩ => by
    rcases RatQ.dense hpr with ⟨m, hpm, hmr⟩
    exact ⟨m, hpm, r, hmr, hnr⟩

def sub (x y : Real) : Real := add x (neg y)

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨sub⟩

theorem add_comm (x y : Real) : x + y = y + x :=
  ext fun _ => ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, h.trans (RatQ.add_comm a b)⟩,
                fun ⟨b, a, hb, ha, h⟩ => ⟨a, b, ha, hb, h.trans (RatQ.add_comm b a)⟩⟩

theorem add_assoc (x y z : Real) : x + y + z = x + (y + z) :=
  ext fun _ => by
    constructor
    · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hq⟩
      exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by rw [hq, hab, RatQ.add_assoc]⟩
    · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hq⟩
      exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by rw [hq, hbc, RatQ.add_assoc]⟩

theorem zero_add (x : Real) : 0 + x = x :=
  ext fun q => by
    constructor
    · rintro ⟨a, b, ha, hb, hq⟩
      have ha0 : a < 0 := ha
      have : a + b < b := by
        have := RatQ.add_lt_add_right ha0 b; rwa [RatQ.zero_add] at this
      exact x.lower (hq ▸ this) hb
    · intro hq
      rcases x.open_up hq with ⟨b, hqb, hb⟩
      refine ⟨q + (-b), b, ?_, hb, by rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]⟩
      show q + (-b) < 0
      have := RatQ.add_lt_add_right hqb (-b)
      rwa [RatQ.add_right_neg] at this

theorem add_zero (x : Real) : x + 0 = x := by rw [add_comm, zero_add]

-- Auxiliary Archimedean spacing lemma for additive inverse
private theorem rat_gap (x : Real) {eps : RatQ} (heps : 0 < eps) :
    ∃ a : RatQ, x.cut a ∧ ¬x.cut (a + eps) := by
  rcases x.nonempty with ⟨a0, ha0⟩
  rcases x.proper with ⟨b0, hb0⟩
  have hdiff : 0 < b0 + (-a0) := by
    have hlt := cut_lt_not_cut ha0 hb0
    have := RatQ.add_lt_add_right hlt (-a0)
    rwa [RatQ.add_right_neg] at this
  rcases RatQ.exists_nat_gt ((b0 + (-a0)) * RatQ.inv eps) with ⟨N, hN⟩
  have step : ∀ k : Nat, ¬x.cut (a0 + RatQ.ofNat k * eps) →
      ∃ a, x.cut a ∧ ¬x.cut (a + eps) := by
    intro k
    induction k with
    | zero =>
      intro h0
      exfalso
      have heq0 : a0 + RatQ.ofNat 0 * eps = a0 := by
        change a0 + 0 * eps = a0; rw [RatQ.zero_mul, RatQ.add_zero]
      rw [heq0] at h0
      exact h0 ha0
    | succ m ih =>
      intro hsm
      by_cases hm : x.cut (a0 + RatQ.ofNat m * eps)
      · refine ⟨a0 + RatQ.ofNat m * eps, hm, ?_⟩
        have heq : a0 + RatQ.ofNat m * eps + eps = a0 + RatQ.ofNat (m + 1) * eps := by
          have h1 : RatQ.ofNat (m + 1) = RatQ.ofNat m + 1 := Quotient.sound (by
            show (Int.ofNat (m + 1)) * (1 * 1) = (Int.ofNat m * 1 + 1 * 1) * 1
            have : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
            rw [this]; omega)
          rw [h1, RatQ.right_distrib, RatQ.one_mul, RatQ.add_assoc]
        rwa [heq]
      · exact ih hm
  apply step N
  intro hNcut
  have hlt : a0 + RatQ.ofNat N * eps < b0 := cut_lt_not_cut hNcut hb0
  have h1 : RatQ.ofNat N * eps < b0 + (-a0) := by
    have := RatQ.add_lt_add_right hlt (-a0)
    rw [RatQ.add_comm a0, RatQ.add_assoc, RatQ.add_right_neg, RatQ.add_zero] at this
    exact this
  have h2 : RatQ.ofNat N < (b0 + (-a0)) * RatQ.inv eps := by
    have := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos heps)
    rwa [RatQ.mul_assoc, RatQ.mul_inv_cancel (Ne.symm heps.2), RatQ.mul_one] at this
  exact RatQ.not_lt_of_ge h2.1 hN

theorem add_left_neg (x : Real) : -x + x = 0 :=
  ext fun q => by
    constructor
    · rintro ⟨a, b, ⟨r, har, hnr⟩, hb, hq⟩
      show q < 0
      have hbr : b < -r := cut_lt_not_cut hb hnr
      have := RatQ.add_lt_add har hbr
      rw [RatQ.add_right_neg] at this
      exact hq ▸ this
    · intro hq
      have hq0 : q < 0 := hq
      have heps : 0 < -q := by
        have := RatQ.neg_lt_neg hq0; simpa [show -(0 : RatQ) = 0 from rfl] using this
      let two : RatQ := 2
      have h2 : (0 : RatQ) < two := RatQ.zero_lt_two
      let half : RatQ := RatQ.inv two
      have hhalf : 0 < half := RatQ.inv_pos h2
      have heps2 : 0 < (-q) * half := RatQ.mul_pos heps hhalf
      rcases rat_gap x heps2 with ⟨b, hb, hnb⟩
      refine ⟨q + (-b), b, ?_, hb, by rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]⟩
      refine ⟨-(b + (-q) * half), ?_, by rwa [RatQ.neg_neg]⟩
      have hhalf2 : half + half = 1 := by
        have : half + half = two * half := by
          rw [show two = 1 + 1 from RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
        rw [this, RatQ.mul_inv_cancel (Ne.symm h2.2)]
      have hneg_add : -(b + (-q) * half) = (-b) + q * half := by
        have h1 : (b + (-q) * half) + ((-b) + q * half) = 0 := by
          have : (-q) * half + q * half = 0 := by
            rw [← RatQ.right_distrib, RatQ.add_left_neg, RatQ.zero_mul]
          calc (b + (-q) * half) + ((-b) + q * half)
              = (b + (-b)) + ((-q) * half + q * half) := by
                rw [RatQ.add_assoc, ← RatQ.add_assoc ((-q) * half), RatQ.add_comm ((-q) * half) (-b),
                    RatQ.add_assoc (-b), ← RatQ.add_assoc]
            _ = 0 := by rw [RatQ.add_right_neg, this, RatQ.add_zero]
        have h2' := congrArg (-(b + (-q) * half) + ·) h1
        rw [← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add, RatQ.add_zero] at h2'
        exact h2'.symm
      rw [hneg_add, RatQ.add_comm q (-b)]
      apply RatQ.add_lt_add_left
      have hq_eq : q = q * half + q * half := by
        rw [← RatQ.left_distrib, hhalf2, RatQ.mul_one]
      have hqh : q * half < 0 := by
        have := RatQ.mul_lt_mul_of_pos_right hq0 hhalf
        rwa [RatQ.zero_mul] at this
      have := RatQ.add_lt_add_left hqh (q * half)
      rwa [RatQ.add_zero, ← hq_eq] at this

theorem add_right_neg (x : Real) : x + (-x) = 0 := by rw [add_comm, add_left_neg]

theorem neg_neg (x : Real) : -(-x) = x := by
  have h1 : -(-x) + (-x) = 0 := add_left_neg (-x)
  have h2 := congrArg (· + x) h1
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h2
  exact h2

theorem add_le_add_right {x y : Real} (h : x ≤ y) (z : Real) : x + z ≤ y + z :=
  fun _ ⟨a, b, ha, hb, hq⟩ => ⟨a, b, h a ha, hb, hq⟩

theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]; exact add_le_add_right h z

theorem add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : Real} (h : x < y) (z : Real) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, fun heq => h.2 ?_⟩
  have := congrArg (· + (-z)) heq
  simpa [add_assoc, add_right_neg, add_zero] using this

theorem add_lt_add_left {x y : Real} (h : x < y) (z : Real) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  have := add_le_add_left (add_le_add_right h (-x)) (-y)
  rwa [add_right_neg, add_zero, ← add_assoc, add_left_neg, zero_add] at this

theorem neg_lt_neg {x y : Real} (h : x < y) : -y < -x := by
  refine ⟨neg_le_neg h.1, fun heq => h.2 ?_⟩
  have := congrArg (- ·) heq; simpa [neg_neg] using this.symm

-- Nonnegative multiplication, then general multiplication
def mulNonneg (x y : Real) (hx : 0 ≤ x) (hy : 0 ≤ y) : Real where
  cut q := q < 0 ∨ ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ x.cut a ∧ y.cut b ∧ q < a * b
  nonempty := ⟨-1, Or.inl (by
    have := RatQ.neg_lt_neg RatQ.zero_lt_one
    simpa [show -(0 : RatQ) = 0 from rfl] using this)⟩
  proper := by
    rcases x.proper with ⟨a, ha⟩
    rcases y.proper with ⟨b, hb⟩
    have ha0 : 0 ≤ a := by
      rcases RatQ.lt_or_ge a 0 with h | h
      · exfalso; exact ha (hx a h)
      · exact h
    have hb0 : 0 ≤ b := by
      rcases RatQ.lt_or_ge b 0 with h | h
      · exfalso; exact hb (hy b h)
      · exact h
    refine ⟨a * b, fun h => ?_⟩
    rcases h with hlt | ⟨a', b', ha'0, hb'0, ha', hb', hlt⟩
    · exact RatQ.not_lt_of_ge (RatQ.mul_nonneg ha0 hb0) hlt
    · have h1 : a' < a := cut_lt_not_cut ha' ha
      have h2 : b' < b := cut_lt_not_cut hb' hb
      have h1' : a' * b' ≤ a * b' := by
        rcases RatQ.lt_or_ge 0 b' with hb'p | hb'z
        · exact (RatQ.mul_lt_mul_of_pos_right h1 hb'p).1
        · have : b' = 0 := RatQ.le_antisymm hb'z hb'0
          rw [this, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
      have h2' : a * b' < a * b :=
        RatQ.mul_lt_mul_of_pos_left h2 (RatQ.lt_of_le_of_lt ha'0 h1)
      exact RatQ.not_lt_of_ge (RatQ.lt_of_le_of_lt h1' h2').1 hlt
  lower hpq := fun h => by
    rcases h with hq | ⟨a, b, ha0, hb0, ha, hb, hq⟩
    · exact Or.inl (RatQ.lt_trans hpq hq)
    · exact Or.inr ⟨a, b, ha0, hb0, ha, hb, RatQ.lt_trans hpq hq⟩
  open_up h := by
    rcases h with hp | ⟨a, b, ha0, hb0, ha, hb, hp⟩
    · rcases RatQ.dense hp with ⟨m, hpm, hm0⟩
      exact ⟨m, hpm, Or.inl hm0⟩
    · rcases RatQ.dense hp with ⟨m, hpm, hmab⟩
      exact ⟨m, hpm, Or.inr ⟨a, b, ha0, hb0, ha, hb, hmab⟩⟩

theorem neg_zero : -(0 : Real) = 0 := by
  have h := add_left_neg (0 : Real); rwa [add_zero] at h

noncomputable def abs (x : Real) : Real :=
  if 0 ≤ x then x else -x

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  unfold abs
  split
  · assumption
  · rename_i h
    have hx : x ≤ 0 := ((lt_or_ge x 0).resolve_right h).1
    have := neg_le_neg hx
    rwa [neg_zero] at this

noncomputable def mul (x y : Real) : Real :=
  if hx : 0 ≤ x then
    if hy : 0 ≤ y then mulNonneg x y hx hy
    else -(mulNonneg x (-y) hx (by
      have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this))
  else
    if hy : 0 ≤ y then -(mulNonneg (-x) y (by
      have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this) hy)
    else mulNonneg (-x) (-y)
      (by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this)
      (by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this)

noncomputable instance : Mul Real := ⟨mul⟩

-- Infimum via negation of sSup
def sInf (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ m, ∀ x, S x → m ≤ x) : Real :=
  -(sSup (fun y => S (-y))
    (let ⟨x, hx⟩ := hne; ⟨-x, by rwa [neg_neg]⟩)
    (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
      have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this⟩))

theorem sInf_le {S : Real → Prop} {hne hbdd} {x : Real} (hx : S x) :
    sInf S hne hbdd ≤ x := by
  unfold sInf
  rw [← neg_neg x]
  apply neg_le_neg
  exact le_sSup (by rwa [neg_neg])

theorem le_sInf {S : Real → Prop} {hne hbdd} {m : Real} (hm : ∀ x, S x → m ≤ x) :
    m ≤ sInf S hne hbdd := by
  unfold sInf
  rw [← neg_neg m]
  apply neg_le_neg
  exact sSup_le fun y hy => by
    have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this

theorem zero_lt_one : (0 : Real) < 1 := by
  rw [lt_iff_exists_rat]
  exact ⟨0, RatQ.zero_lt_one, fun h => h.2 rfl⟩

theorem exists_nat_gt (x : Real) : ∃ n : Nat, x < ofNat n := by
  rcases x.proper with ⟨q, hq⟩
  rcases RatQ.exists_nat_gt q with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [lt_iff_exists_rat]
  exact ⟨q, hn, hq⟩

end Real

-- ============================================================================
-- SECTION 3: ZORN'S LEMMA, ULTRAFILTERS, AND ULTRAFILTER LIMITS
-- ============================================================================

section Zorn

-- Bourbaki-Witt fixed-point theorem -> Zorn's Lemma
universe u

variable {α : Type u} (r : α → α → Prop)

def IsChain (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → r x y ∨ r y x

def IsUpperBound (C : α → Prop) (u : α) : Prop :=
  ∀ x, C x → r x u

def IsMaximal (m : α) : Prop :=
  ∀ x, r m x → r x m

-- Classical Zorn's lemma for preorders (refl, trans) with upper bounds for chains
theorem zorn_preorder
    (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hchain : ∀ C : α → Prop, IsChain r C → ∃ u, IsUpperBound r C u) :
    ∃ m : α, IsMaximal r m := by
  apply Classical.byContradiction
  intro hnomax
  -- For every chain C, pick a strict upper bound f(C)
  have hstrict : ∀ C : α → Prop, IsChain r C →
      ∃ b, IsUpperBound r C b ∧ ∀ x, C x → ¬r b x := by
    intro C hC
    rcases hchain C hC with ⟨u, hu⟩
    have hnotm : ¬IsMaximal r u := fun hm => hnomax ⟨u, hm⟩
    have hex : ∃ b, r u b ∧ ¬r b u :=
      Classical.byContradiction fun hall => hnotm fun x hux =>
        Classical.byContradiction fun hnx => hall ⟨x, hux, hnx⟩
    rcases hex with ⟨b, hub, hbu⟩
    refine ⟨b, fun x hx => htrans x u b (hu x hx) hub, fun x hx hbx => ?_⟩
    exact hbu (htrans b x u hbx (hu x hx))
  -- Define a choice function f on chains
  let f : {C : α → Prop // IsChain r C} → α := fun C => Classical.choose (hstrict C.1 C.2)
  have hf_ub : ∀ C, IsUpperBound r C.1 (f C) := fun C => (Classical.choose_spec (hstrict C.1 C.2)).1
  have hf_strict : ∀ C, ∀ x, C.1 x → ¬r (f C) x := fun C => (Classical.choose_spec (hstrict C.1 C.2)).2
  -- A set A is a "tower" if it is a chain, closed under f of initial segments, and well-ordered
  -- Simpler: use the Bourbaki-Witt / Lewin proof of Zorn's Lemma via "good" chains!
  let seg (A : α → Prop) (x : α) : α → Prop := fun y => A y ∧ r y x ∧ ¬r x y
  let IsGood (A : α → Prop) : Prop :=
    IsChain r A ∧
    (∀ B : α → Prop, (∀ x, B x → A x) → (∃ x, B x) → ∃ m, B m ∧ ∀ x, B x → r m x) ∧
    (∀ x, A x → ∃ hseg : IsChain r (seg A x), x = f ⟨seg A x, hseg⟩)
  -- Helper: in a good chain, r is antisymmetric on A
  have good_antisymm : ∀ {A}, IsGood A → ∀ {x y}, A x → A y → r x y → r y x → x = y := by
    intro A hA x y hx hy hxy hyx
    have hseg_eq : seg A x = seg A y := by
      funext z; apply propext; constructor
      · rintro ⟨hz, hzx, hxz⟩
        exact ⟨hz, htrans z x y hzx hxy, fun hyz => hxz (htrans x y z hxy hyz)⟩
      · rintro ⟨hz, hzy, hyz⟩
        exact ⟨hz, htrans z y x hzy hyx, fun hxz => hyz (htrans y x z hyx hxz)⟩
    rcases hA.2.2 x hx with ⟨hsx, hfx⟩
    rcases hA.2.2 y hy with ⟨hsy, hfy⟩
    rw [hfx, hfy]; congr 1
    exact Subtype.ext hseg_eq
  -- Comparability of two good chains: one is a subset of the other (and initial segment!)
  have good_init_or_sub : ∀ {A B}, IsGood A → IsGood B →
      (∀ x, A x → B x) ∨ (∀ x, B x → A x) := by
    intro A B hA hB
    -- Let M = {x | A x ∧ B x ∧ seg A x = seg B x}
    let M : α → Prop := fun x => A x ∧ B x ∧ seg A x = seg B x
    -- M is downward closed in A and in B
    have hM_down_A : ∀ {x y}, M x → seg A x y → M y := by
      intro x y hMx hy
      have hBy : seg B x y := hMx.2.2 ▸ hy
      refine ⟨hy.1, hBy.1, ?_⟩
      funext z; apply propext; constructor
      · rintro ⟨hAz, hzy, hyz⟩
        have hzx : seg A x z := ⟨hAz, htrans z y x hzy hy.2.1, fun hxz =>
          hy.2.2 (htrans x z y hxz hzy)⟩
        have hBz : seg B x z := hMx.2.2 ▸ hzx
        exact ⟨hBz.1, hzy, hyz⟩
      · rintro ⟨hBz, hzy, hyz⟩
        have hzx : seg B x z := ⟨hBz, htrans z y x hzy hBy.2.1, fun hxz =>
          hBy.2.2 (htrans x z y hxz hzy)⟩
        have hAz : seg A x z := hMx.2.2.symm ▸ hzx
        exact ⟨hAz.1, hzy, hyz⟩
    by_cases hAM : ∀ x, A x → M x
    · exact Or.inl fun x hx => (hAM x hx).2.1
    · by_cases hBM : ∀ x, B x → M x
      · exact Or.inr fun x hx => (hBM x hx).1
      · exfalso
        -- Pick least a ∈ A \ M and least b ∈ B \ M
        have hAex : ∃ x, A x ∧ ¬M x :=
          Classical.byContradiction fun h => hAM fun x hx =>
            Classical.byContradiction fun hm => h ⟨x, hx, hm⟩
        have hBex : ∃ x, B x ∧ ¬M x :=
          Classical.byContradiction fun h => hBM fun x hx =>
            Classical.byContradiction fun hm => h ⟨x, hx, hm⟩
        rcases hA.2.1 (fun x => A x ∧ ¬M x) (fun _ h => h.1) hAex with ⟨a, ⟨haA, haM⟩, haMin⟩
        rcases hB.2.1 (fun x => B x ∧ ¬M x) (fun _ h => h.1) hBex with ⟨b, ⟨hbB, hbM⟩, hbMin⟩
        -- Show seg A a = M and seg B b = M
        have hsegA : seg A a = M := by
          funext x; apply propext; constructor
          · rintro ⟨hxA, hxa, hax⟩
            exact Classical.byContradiction fun hxM => hax (haMin x ⟨hxA, hxM⟩)
          · intro hxM
            refine ⟨hxM.1, ?_, ?_⟩
            · rcases hA.1 x a hxM.1 haA with hxa | hax
              · exact hxa
              · exfalso
                by_cases hxa' : r x a
                · exact haM (good_antisymm hA hxM.1 haA hxa' hax ▸ hxM)
                · exact haM (hM_down_A hxM ⟨haA, hax, hxa'⟩)
            · intro hax
              by_cases hxa' : r x a
              · exact haM (good_antisymm hA hxM.1 haA hxa' hax ▸ hxM)
              · exact haM (hM_down_A hxM ⟨haA, hax, hxa'⟩)
        have hsegB : seg B b = M := by
          funext x; apply propext; constructor
          · rintro ⟨hxB, hxb, hbx⟩
            exact Classical.byContradiction fun hxM => hbx (hbMin x ⟨hxB, hxM⟩)
          · intro hxM
            refine ⟨hxM.2.1, ?_, ?_⟩
            · rcases hB.1 x b hxM.2.1 hbB with hxb | hbx
              · exact hxb
              · exfalso
                by_cases hxb' : r x b
                · exact hbM (good_antisymm hB hxM.2.1 hbB hxb' hbx ▸ hxM)
                · have hM_down_B : ∀ {u v}, M u → seg B u v → M v := by
                    intro u v hMu hv
                    exact hM_down_A hMu (hMu.2.2.symm ▸ hv)
                  exact hbM (hM_down_B hxM ⟨hbB, hbx, hxb'⟩)
            · intro hbx
              by_cases hxb' : r x b
              · exact hbM (good_antisymm hB hxM.2.1 hbB hxb' hbx ▸ hxM)
              · have hM_down_B : ∀ {u v}, M u → seg B u v → M v := by
                  intro u v hMu hv
                  exact hM_down_A hMu (hMu.2.2.symm ▸ hv)
                exact hbM (hM_down_B hxM ⟨hbB, hbx, hxb'⟩)
        rcases hA.2.2 a haA with ⟨hsa, hfa⟩
        rcases hB.2.2 b hbB with ⟨hsb, hfb⟩
        have hab : a = b := by
          rw [hfa, hfb]; congr 1; exact Subtype.ext (hsegA.trans hsegB.symm)
        have haM' : M a := ⟨haA, hab ▸ hbB, hsegA.trans (hab ▸ hsegB.symm)⟩
        exact haM haM'
  -- Notice also: if A, B are good and x ∈ A ∩ B, then seg A x = seg B x!
  have good_seg_eq : ∀ {A B}, IsGood A → IsGood B → ∀ {x}, A x → B x → seg A x = seg B x := by
    intro A B hA hB x hxA hxB
    -- If y ∈ A with y < x, and A ⊆ B, then y ∈ B with y < x.
    -- Conversely, if y ∈ B with y < x and A ⊆ B, could y ∉ A?
    -- Actually prove M = A or M = B from the proof above:
    -- Even simpler: let U = ⋃ {A | IsGood A}. Prove directly that U is Good!
    -- Wait: to prove seg U x = seg A x, we need: if A, B are good and A ⊆ B and x ∈ A,
    -- then seg A x = seg B x (i.e. A is an initial segment of B).
    have hinit : ∀ {P Q}, IsGood P → IsGood Q → (∀ z, P z → Q z) →
        ∀ {u v}, P u → seg Q u v → P v := by
      intro P Q hP hQ hPQ u v hu hv
      let M : α → Prop := fun z => P z ∧ Q z ∧ seg P z = seg Q z
      have hM_down_P : ∀ {x y}, M x → seg P x y → M y := by
        intro x y hMx hy
        have hQy : seg Q x y := hMx.2.2 ▸ hy
        refine ⟨hy.1, hQy.1, ?_⟩
        funext z; apply propext; constructor
        · rintro ⟨hPz, hzy, hyz⟩
          have hzx : seg P x z := ⟨hPz, htrans z y x hzy hy.2.1, fun hxz =>
            hy.2.2 (htrans x z y hxz hzy)⟩
          exact ⟨(hMx.2.2 ▸ hzx).1, hzy, hyz⟩
        · rintro ⟨hQz, hzy, hyz⟩
          have hzx : seg Q x z := ⟨hQz, htrans z y x hzy hQy.2.1, fun hxz =>
            hQy.2.2 (htrans x z y hxz hzy)⟩
          exact ⟨(hMx.2.2.symm ▸ hzx).1, hzy, hyz⟩
      have hPM : ∀ z, P z → M z := by
        apply Classical.byContradiction
        intro hnot
        have hPex : ∃ z, P z ∧ ¬M z :=
          Classical.byContradiction fun h => hnot fun z hz =>
            Classical.byContradiction fun hm => h ⟨z, hz, hm⟩
        rcases hP.2.1 (fun z => P z ∧ ¬M z) (fun _ h => h.1) hPex with ⟨a, ⟨haP, haM⟩, haMin⟩
        have hQex : ∃ z, Q z ∧ ¬M z := ⟨a, hPQ a haP, haM⟩
        rcases hQ.2.1 (fun z => Q z ∧ ¬M z) (fun _ h => h.1) hQex with ⟨b, ⟨hbQ, hbM⟩, hbMin⟩
        have hsegP : seg P a = M := by
          funext z; apply propext; constructor
          · rintro ⟨hzP, hza, haz⟩; exact Classical.byContradiction fun hzM => haz (haMin z ⟨hzP, hzM⟩)
          · intro hzM
            refine ⟨hzM.1, ?_, ?_⟩
            · rcases hP.1 z a hzM.1 haP with hza | haz
              · exact hza
              · exfalso
                by_cases hza' : r z a
                · exact haM (good_antisymm hP hzM.1 haP hza' haz ▸ hzM)
                · exact haM (hM_down_P hzM ⟨haP, haz, hza'⟩)
            · intro haz
              by_cases hza' : r z a
              · exact haM (good_antisymm hP hzM.1 haP hza' haz ▸ hzM)
              · exact haM (hM_down_P hzM ⟨haP, haz, hza'⟩)
        have hsegQ : seg Q b = M := by
          funext z; apply propext; constructor
          · rintro ⟨hzQ, hzb, hbz⟩; exact Classical.byContradiction fun hzM => hbz (hbMin z ⟨hzQ, hzM⟩)
          · intro hzM
            refine ⟨hzM.2.1, ?_, ?_⟩
            · rcases hQ.1 z b hzM.2.1 hbQ with hzb | hbz
              · exact hzb
              · exfalso
                by_cases hzb' : r z b
                · exact hbM (good_antisymm hQ hzM.2.1 hbQ hzb' hbz ▸ hzM)
                · exact hbM (hM_down_P hzM (hzM.2.2.symm ▸ ⟨hbQ, hbz, hzb'⟩))
            · intro hbz
              by_cases hzb' : r z b
              · exact hbM (good_antisymm hQ hzM.2.1 hbQ hzb' hbz ▸ hzM)
              · exact hbM (hM_down_P hzM (hzM.2.2.symm ▸ ⟨hbQ, hbz, hzb'⟩))
        rcases hP.2.2 a haP with ⟨hsa, hfa⟩
        rcases hQ.2.2 b hbQ with ⟨hsb, hfb⟩
        have hab : a = b := by rw [hfa, hfb]; congr 1; exact Subtype.ext (hsegP.trans hsegQ.symm)
        exact haM ⟨haP, hab ▸ hbQ, hsegP.trans (hab ▸ hsegQ.symm)⟩
      exact ((hPM u hu).2.2.symm ▸ hv).1
    rcases good_init_or_sub hA hB with hAB | hBA
    · funext y; apply propext; constructor
      · rintro ⟨hyA, hyx, hxy⟩; exact ⟨hAB y hyA, hyx, hxy⟩
      · intro hy; exact ⟨hinit hA hB hAB hxA hy, hy.2.1, hy.2.2⟩
    · funext y; apply propext; constructor
      · intro hy; exact ⟨hinit hB hA hBA hxB hy, hy.2.1, hy.2.2⟩
      · rintro ⟨hyB, hyx, hxy⟩; exact ⟨hBA y hyB, hyx, hxy⟩
  -- Now let U be the union of all good chains
  let U : α → Prop := fun x => ∃ A, IsGood A ∧ A x
  have hU_chain : IsChain r U := by
    rintro x y ⟨A, hA, hxA⟩ ⟨B, hB, hyB⟩
    rcases good_init_or_sub hA hB with hAB | hBA
    · exact hB.1 x y (hAB x hxA) hyB
    · exact hA.1 x y hxA (hBA y hyB)
  have hU_seg : ∀ {A}, IsGood A → ∀ {x}, A x → seg U x = seg A x := by
    intro A hA x hxA
    funext y; apply propext; constructor
    · rintro ⟨⟨B, hB, hyB⟩, hyx, hxy⟩
      rcases good_init_or_sub hA hB with hAB | hBA
      · have hseq := good_seg_eq hA hB hxA (hAB x hxA)
        have : seg B x y := ⟨hyB, hyx, hxy⟩
        exact hseq.symm ▸ this
      · exact ⟨hBA y hyB, hyx, hxy⟩
    · rintro ⟨hyA, hyx, hxy⟩
      exact ⟨⟨A, hA, hyA⟩, hyx, hxy⟩
  have hU_good : IsGood U := by
    refine ⟨hU_chain, ?_, ?_⟩
    · intro B hBU ⟨x0, hx0⟩
      rcases hBU x0 hx0 with ⟨A, hA, hx0A⟩
      -- Least element of B ∩ A is least in B!
      rcases hA.2.1 (fun y => B y ∧ A y) (fun _ h => h.2) ⟨x0, hx0, hx0A⟩ with ⟨m, ⟨hmB, hmA⟩, hmMin⟩
      refine ⟨m, hmB, fun y hyB => ?_⟩
      by_cases hyA : A y
      · exact hmMin y ⟨hyB, hyA⟩
      · rcases hU_chain m y (hBU m hmB) (hBU y hyB) with hmy | hym
        · exact hmy
        · exfalso
          by_cases hmy' : r m y
          · -- y ∈ U and m ∈ A, wait: pick good C containing y
            rcases hBU y hyB with ⟨C, hC, hyC⟩
            rcases good_init_or_sub hA hC with hAC | hCA
            · have := good_antisymm hC (hAC m hmA) hyC hmy' hym
              exact hyA (this ▸ hmA)
            · exact hyA (hCA y hyC)
          · have hyseg : seg U m y := ⟨hBU y hyB, hym, hmy'⟩
            have : seg A m y := hU_seg hA hmA ▸ hyseg
            exact hyA this.1
    · intro x ⟨A, hA, hxA⟩
      rcases hA.2.2 x hxA with ⟨hsa, hfx⟩
      have hsu : IsChain r (seg U x) := hU_seg hA hxA ▸ hsa
      exact ⟨hsu, hfx.trans (congrArg f (Subtype.ext (hU_seg hA hxA).symm))⟩
  -- Now extend U by f(U)!
  let u := f ⟨U, hU_chain⟩
  have hu_ub : IsUpperBound r U u := hf_ub ⟨U, hU_chain⟩
  have hu_strict : ∀ x, U x → ¬r u x := hf_strict ⟨U, hU_chain⟩
  let U' : α → Prop := fun x => U x ∨ x = u
  have hU'_good : IsGood U' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x y (hx | rfl) (hy | rfl)
      · exact hU_chain x y hx hy
      · exact Or.inl (hu_ub x hx)
      · exact Or.inr (hu_ub y hy)
      · exact Or.inl (hrefl u)
    · intro B hBU' ⟨x0, hx0⟩
      by_cases hexU : ∃ y, B y ∧ U y
      · rcases hU_good.2.1 (fun y => B y ∧ U y) (fun _ h => h.2) hexU with ⟨m, ⟨hmB, hmU⟩, hmMin⟩
        refine ⟨m, hmB, fun y hyB => ?_⟩
        rcases hBU' y hyB with hyU | rfl
        · exact hmMin y ⟨hyB, hyU⟩
        · exact hu_ub m hmU
      · refine ⟨u, ?_, fun y hyB => ?_⟩
        · rcases hBU' x0 hx0 with hx0U | rfl
          · exfalso; exact hexU ⟨x0, hx0, hx0U⟩
          · exact hx0
        · rcases hBU' y hyB with hyU | rfl
          · exfalso; exact hexU ⟨y, hyB, hyU⟩
          · exact hrefl u
    · intro x hx
      rcases hx with hxU | rfl
      · have hseg : seg U' x = seg U x := by
          funext y; apply propext; constructor
          · rintro ⟨hyU | rfl, hyx, hxy⟩
            · exact ⟨hyU, hyx, hxy⟩
            · exfalso; exact hu_strict x hxU hyx
          · rintro ⟨hyU, hyx, hxy⟩
            exact ⟨Or.inl hyU, hyx, hxy⟩
        rcases hU_good.2.2 x hxU with ⟨hsu, hfx⟩
        exact ⟨hseg ▸ hsu, hfx.trans (congrArg f (Subtype.ext hseg.symm))⟩
      · have hseg : seg U' u = U := by
          funext y; apply propext; constructor
          · rintro ⟨hyU | rfl, _, huy⟩
            · exact hyU
            · exfalso; exact huy (hrefl u)
          · intro hyU
            exact ⟨Or.inl hyU, hu_ub y hyU, hu_strict y hyU⟩
        refine ⟨hseg ▸ hU_chain, ?_⟩
        change f ⟨U, hU_chain⟩ = f ⟨seg U' u, _⟩
        congr 1; exact Subtype.ext hseg.symm
  -- Then u ∈ U' and U' is good, so u ∈ U, contradicting hu_strict!
  have huU : U u := ⟨U', hU'_good, Or.inr rfl⟩
  exact hu_strict u huU (hrefl u)

end Zorn

-- ============================================================================
-- SECTION 4: ULTRAFILTERS AND ULTRAFILTER LIMITS OF BOUNDED REAL FUNCTIONS
-- ============================================================================

section Ultrafilter

universe u

structure Filter (I : Type u) where
  sets : (I → Prop) → Prop
  univ_mem : sets (fun _ => True)
  empty_not_mem : ¬sets (fun _ => False)
  inter_mem : ∀ {A B}, sets A → sets B → sets (fun i => A i ∧ B i)
  upward : ∀ {A B}, (∀ i, A i → B i) → sets A → sets B

def IsUltrafilter {I : Type u} (U : Filter I) : Prop :=
  ∀ A : I → Prop, U.sets A ∨ U.sets (fun i => ¬A i)

theorem ultrafilter_extends {I : Type u} (F0 : Filter I) :
    ∃ U : Filter I, (∀ A, F0.sets A → U.sets A) ∧ IsUltrafilter U := by
  let S := {F : Filter I // ∀ A, F0.sets A → F.sets A}
  let r : S → S → Prop := fun F G => ∀ A, F.1.sets A → G.1.sets A
  have hrefl : ∀ F, r F F := fun _ _ h => h
  have htrans : ∀ F G H, r F G → r G H → r F H := fun _ _ _ h1 h2 A h => h2 A (h1 A h)
  have hchain : ∀ C : S → Prop, IsChain r C → ∃ U, IsUpperBound r C U := by
    intro C hC
    by_cases hne : ∃ F, C F
    · let setsU : (I → Prop) → Prop := fun A => ∃ F, C F ∧ F.1.sets A
      let hF : Filter I := {
        sets := setsU
        univ_mem := let ⟨F, hFC⟩ := hne; ⟨F, hFC, F.1.univ_mem⟩
        empty_not_mem := fun ⟨F, _, hF⟩ => F.1.empty_not_mem hF
        inter_mem := fun ⟨F1, hC1, h1⟩ ⟨F2, hC2, h2⟩ => by
          rcases hC F1 F2 hC1 hC2 with h12 | h21
          · exact ⟨F2, hC2, F2.1.inter_mem (h12 _ h1) h2⟩
          · exact ⟨F1, hC1, F1.1.inter_mem h1 (h21 _ h2)⟩
        upward := fun hsub ⟨F, hFC, hA⟩ => ⟨F, hFC, F.1.upward hsub hA⟩
      }
      refine ⟨⟨hF, fun A hA => let ⟨F, hFC⟩ := hne; ⟨F, hFC, F.2 A hA⟩⟩, ?_⟩
      intro F hFC A hA
      exact ⟨F, hFC, hA⟩
    · refine ⟨⟨F0, fun _ h => h⟩, fun F hFC => ?_⟩
      exfalso; exact hne ⟨F, hFC⟩
  rcases zorn_preorder r hrefl htrans hchain with ⟨U, hUmax⟩
  refine ⟨U.1, U.2, fun A => ?_⟩
  by_cases hA : U.1.sets A
  · exact Or.inl hA
  · right
    -- If ¬∃ B ∈ U, B ∩ A = ∅, then we can add A to U!
    by_cases hcompat : ∀ B, U.1.sets B → ∃ i, B i ∧ A i
    · exfalso
      let sets' : (I → Prop) → Prop := fun C => ∃ B, U.1.sets B ∧ ∀ i, B i ∧ A i → C i
      let U' : Filter I := {
        sets := sets'
        univ_mem := ⟨fun _ => True, U.1.univ_mem, fun _ _ => trivial⟩
        empty_not_mem := fun ⟨B, hB, hsub⟩ => by
          rcases hcompat B hB with ⟨i, hiB, hiA⟩
          exact hsub i ⟨hiB, hiA⟩
        inter_mem := fun ⟨B1, hB1, h1⟩ ⟨B2, hB2, h2⟩ =>
          ⟨fun i => B1 i ∧ B2 i, U.1.inter_mem hB1 hB2,
           fun i ⟨⟨hb1, hb2⟩, ha⟩ => ⟨h1 i ⟨hb1, ha⟩, h2 i ⟨hb2, ha⟩⟩⟩
        upward := fun hsub ⟨B, hB, h1⟩ => ⟨B, hB, fun i h => hsub i (h1 i h)⟩
      }
      have hUU' : r U ⟨U', fun C hC => ⟨C, U.2 C hC, fun _ h => h.1⟩⟩ :=
        fun C hC => ⟨C, hC, fun _ h => h.1⟩
      have hU'U := hUmax ⟨U', fun C hC => ⟨C, U.2 C hC, fun _ h => h.1⟩⟩ hUU'
      exact hA (hU'U A ⟨fun _ => True, U.1.univ_mem, fun _ h => h.2⟩)
    · have hex : ∃ B, U.1.sets B ∧ ∀ i, B i → ¬A i :=
        Classical.byContradiction fun hall => hcompat fun B hB =>
          Classical.byContradiction fun hnone =>
            hall ⟨B, hB, fun i hiB hiA => hnone ⟨i, hiB, hiA⟩⟩
      rcases hex with ⟨B, hB, hsub⟩
      exact U.1.upward hsub hB

-- Ultrafilter limit of a bounded real-valued function f : I → Real
noncomputable def ulim {I : Type u} (U : Filter I) (_hU : IsUltrafilter U)
    (f : I → Real) (m M : Real) (hm : ∀ i, m ≤ f i) (hM : ∀ i, f i ≤ M) : Real :=
  Real.sSup (fun r : Real => U.sets (fun i => r ≤ f i))
    ⟨m, U.upward (fun i _ => hm i) U.univ_mem⟩
    ⟨M, fun r hr => by
      rcases Real.lt_or_ge M r with hlt | hle
      · exfalso
        have hdisj : U.sets (fun _ => False) :=
          U.upward (fun i hri => Real.not_lt_of_ge (hM i) (Real.lt_of_lt_of_le hlt hri)) hr
        exact U.empty_not_mem hdisj
      · exact hle⟩

theorem ulim_ge_of_mem {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f : I → Real} {m M : Real} {hm hM} {r : Real}
    (hr : U.sets (fun i => r ≤ f i)) :
    r ≤ ulim U hU f m M hm hM :=
  Real.le_sSup hr

theorem ulim_le_of_mem {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f : I → Real} {m M : Real} {hm hM} {r : Real}
    (hr : U.sets (fun i => f i ≤ r)) :
    ulim U hU f m M hm hM ≤ r := by
  apply Real.sSup_le
  intro s hs
  rcases Real.lt_or_ge r s with hlt | hle
  · exfalso
    have hboth := U.inter_mem hs hr
    have hempty := U.upward (fun i ⟨hsi, hir⟩ =>
      Real.not_lt_of_ge (Real.le_trans hsi hir) hlt) hboth
    exact U.empty_not_mem hempty
  · exact hle

theorem ulim_mem_gt {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f : I → Real} {m M : Real} {hm hM} {r : Real}
    (hr : r < ulim U hU f m M hm hM) :
    U.sets (fun i => r ≤ f i) := by
  rcases hU (fun i => r ≤ f i) with h | h
  · exact h
  · exfalso
    have hle : U.sets (fun i => f i ≤ r) :=
      U.upward (fun i hni => ((Real.lt_or_ge (f i) r).resolve_right hni).1) h
    exact Real.not_lt_of_ge (ulim_le_of_mem hle) hr

theorem ulim_mem_lt {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f : I → Real} {m M : Real} {hm hM} {r : Real}
    (hr : ulim U hU f m M hm hM < r) :
    U.sets (fun i => f i ≤ r) := by
  rcases hU (fun i => f i ≤ r) with h | h
  · exact h
  · exfalso
    have hge : U.sets (fun i => r ≤ f i) :=
      U.upward (fun i hni => ((Real.lt_or_ge r (f i)).resolve_right hni).1) h
    exact Real.not_lt_of_ge (ulim_ge_of_mem hge) hr

end Ultrafilter

-- ============================================================================
-- SECTION 4B: ORDERED FIELD AXIOMS FOR REAL & LINEARITY OF ULTRAFILTER LIMITS
-- ============================================================================

namespace Real

theorem sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

theorem neg_add (x y : Real) : -(x + y) = -x + (-y) := by
  have h : (x + y) + (-x + (-y)) = 0 := by
    calc (x + y) + (-x + (-y))
        = (x + (-x)) + (y + (-y)) := by
          rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x), ← add_assoc]
      _ = 0 := by rw [add_right_neg, add_right_neg, add_zero]
  have h2 := congrArg (-(x + y) + ·) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2.symm

theorem le_of_forall_pos_le_add {x y : Real} (h : ∀ eps : Real, 0 < eps → x ≤ y + eps) :
    x ≤ y := by
  rcases lt_or_ge y x with hlt | hle
  · exfalso
    have hdiff : 0 < x - y := by
      have := add_lt_add_right hlt (-y); rwa [add_right_neg] at this
    have hpos_rat : ∃ r : RatQ, 0 < r ∧ (x - y).cut r := by
      rcases lt_iff_exists_rat.mp hdiff with ⟨q, hq, hnq⟩
      rcases (x - y).open_up hq with ⟨r, hqr, hr⟩
      have h0q : (0 : RatQ) ≤ q := by
        rcases RatQ.lt_or_ge q 0 with hlt0 | hge0
        · exfalso; exact hnq hlt0
        · exact hge0
      exact ⟨r, RatQ.lt_of_le_of_lt h0q hqr, hr⟩
    rcases hpos_rat with ⟨r, hr0, hr⟩
    have heps : (0 : Real) < ofRat r := lt_iff_exists_rat.mpr ⟨0, hr0, fun h => h.2 rfl⟩
    have hle' := h (ofRat r) heps
    have hsub : x - y ≤ ofRat r := by
      have := add_le_add_right hle' (-y)
      rw [add_comm y (ofRat r), add_assoc, add_right_neg, add_zero] at this
      exact this
    exact (hsub r hr).2 rfl
  · exact hle

theorem mulNonneg_comm {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulNonneg x y hx hy = mulNonneg y x hy hx :=
  ext fun q => by
    constructor
    · rintro (h | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [RatQ.mul_comm]⟩
    · rintro (h | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [RatQ.mul_comm]⟩

theorem mulNonneg_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mulNonneg x y hx hy :=
  fun _ hq => Or.inl hq

theorem mulNonneg_zero_left {y : Real} (hy : 0 ≤ y) :
    mulNonneg 0 y (le_refl 0) hy = 0 :=
  ext fun q => by
    constructor
    · rintro (h | ⟨a, _, ha0, _, ha, _, _⟩)
      · exact h
      · exfalso; exact RatQ.not_lt_of_ge ha0 ha
    · intro h; exact Or.inl h

theorem mulNonneg_one_left {y : Real} (hy : 0 ≤ y) :
    mulNonneg 1 y zero_lt_one.1 hy = y :=
  ext fun q => by
    constructor
    · rintro (h | ⟨a, b, ha0, hb0, ha, hb, hq⟩)
      · exact hy q h
      · have ha1 : a < 1 := ha
        have hab : a * b ≤ b := by
          rcases RatQ.lt_or_ge 0 b with hbp | hbz
          · have hlt := RatQ.mul_lt_mul_of_pos_right ha1 hbp
            rw [RatQ.one_mul] at hlt
            exact hlt.1
          · have hb0' : b = 0 := RatQ.le_antisymm hbz hb0
            rw [hb0', RatQ.mul_zero]; exact RatQ.le_refl 0
        exact y.lower (RatQ.lt_of_lt_of_le hq hab) hb
    · intro hq
      rcases RatQ.lt_or_ge q 0 with hqn | hqp
      · exact Or.inl hqn
      · rcases y.open_up hq with ⟨b, hqb, hb⟩
        have hb_pos : 0 < b := RatQ.lt_of_le_of_lt hqp hqb
        have hqb1 : q * RatQ.inv b < 1 := by
          have := RatQ.mul_lt_mul_of_pos_right hqb (RatQ.inv_pos hb_pos)
          rwa [RatQ.mul_inv_cancel (Ne.symm hb_pos.2)] at this
        rcases RatQ.dense hqb1 with ⟨a, hqa, ha1⟩
        have ha0 : 0 ≤ a :=
          RatQ.le_trans (RatQ.mul_nonneg hqp (RatQ.inv_pos hb_pos).1) hqa.1
        refine Or.inr ⟨a, b, ha0, hb_pos.1, ha1, hb, ?_⟩
        have := RatQ.mul_lt_mul_of_pos_right hqa hb_pos
        rwa [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv b) b,
             RatQ.mul_inv_cancel (Ne.symm hb_pos.2), RatQ.mul_one] at this

theorem mulNonneg_le_mulNonneg {x1 x2 y1 y2 : Real}
    {hx1 : 0 ≤ x1} {hx2 : 0 ≤ x2} {hy1 : 0 ≤ y1} {hy2 : 0 ≤ y2}
    (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    mulNonneg x1 y1 hx1 hy1 ≤ mulNonneg x2 y2 hx2 hy2 := by
  intro q hq
  rcases hq with h | ⟨a, b, ha0, hb0, ha, hb, hq⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, ha0, hb0, hx a ha, hy b hb, hq⟩

theorem mulNonneg_assoc {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg (mulNonneg x y hx hy) z (mulNonneg_nonneg hx hy) hz =
    mulNonneg x (mulNonneg y z hy hz) hx (mulNonneg_nonneg hy hz) :=
  ext fun q => by
    constructor
    · rintro (h | ⟨ab, c, hab0, hc0, hab, hc, hq⟩)
      · exact Or.inl h
      · rcases hab with habn | ⟨a, b, ha0, hb0, ha, hb, hablt⟩
        · exfalso; exact RatQ.not_lt_of_ge hab0 habn
        · refine Or.inr ⟨a, b * c, ha0, RatQ.mul_nonneg hb0 hc0, ha, ?_, ?_⟩
          · rcases y.open_up hb with ⟨b', hbb', hb'⟩
            rcases z.open_up hc with ⟨c', hcc', hc'⟩
            have hb'0 : 0 < b' := RatQ.lt_of_le_of_lt hb0 hbb'
            have hc'0 : 0 < c' := RatQ.lt_of_le_of_lt hc0 hcc'
            refine Or.inr ⟨b', c', hb'0.1, hc'0.1, hb', hc', ?_⟩
            have h1 : b * c ≤ b' * c := by
              rcases RatQ.lt_or_ge 0 c with hcp | hcz
              · exact (RatQ.mul_lt_mul_of_pos_right hbb' hcp).1
              · rw [RatQ.le_antisymm hcz hc0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
            exact RatQ.lt_of_le_of_lt h1 (RatQ.mul_lt_mul_of_pos_left hcc' hb'0)
          · rw [← RatQ.mul_assoc]
            have h1 : ab * c ≤ (a * b) * c := by
              rcases RatQ.lt_or_ge 0 c with hcp | hcz
              · exact (RatQ.mul_lt_mul_of_pos_right hablt hcp).1
              · rw [RatQ.le_antisymm hcz hc0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
            exact RatQ.lt_of_lt_of_le hq h1
    · rintro (h | ⟨a, bc, ha0, hbc0, ha, hbc, hq⟩)
      · exact Or.inl h
      · rcases hbc with hbcn | ⟨b, c, hb0, hc0, hb, hc, hbclt⟩
        · exfalso; exact RatQ.not_lt_of_ge hbc0 hbcn
        · refine Or.inr ⟨a * b, c, RatQ.mul_nonneg ha0 hb0, hc0, ?_, hc, ?_⟩
          · rcases x.open_up ha with ⟨a', haa', ha'⟩
            rcases y.open_up hb with ⟨b', hbb', hb'⟩
            have ha'0 : 0 < a' := RatQ.lt_of_le_of_lt ha0 haa'
            have hb'0 : 0 < b' := RatQ.lt_of_le_of_lt hb0 hbb'
            refine Or.inr ⟨a', b', ha'0.1, hb'0.1, ha', hb', ?_⟩
            have h1 : a * b ≤ a' * b := by
              rcases RatQ.lt_or_ge 0 b with hbp | hbz
              · exact (RatQ.mul_lt_mul_of_pos_right haa' hbp).1
              · rw [RatQ.le_antisymm hbz hb0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
            exact RatQ.lt_of_le_of_lt h1 (RatQ.mul_lt_mul_of_pos_left hbb' ha'0)
          · rw [RatQ.mul_assoc]
            have h1 : a * bc ≤ a * (b * c) := by
              rcases RatQ.lt_or_ge 0 a with hap | haz
              · exact (RatQ.mul_lt_mul_of_pos_left hbclt hap).1
              · rw [RatQ.le_antisymm haz ha0, RatQ.zero_mul, RatQ.zero_mul]; exact RatQ.le_refl 0
            exact RatQ.lt_of_lt_of_le hq h1

theorem mulNonneg_add_left {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg x (y + z) hx (by simpa [add_zero] using add_le_add hy hz) =
    mulNonneg x y hx hy + mulNonneg x z hx hz :=
  ext fun q => by
    constructor
    · rintro (hq | ⟨a, bc, ha0, hbc0, ha, ⟨b, c, hb, hc, hbc⟩, hqlt⟩)
      · -- q < 0: split q = q/2 + q/2
        let half := RatQ.inv 2
        have hhalf : 0 < half := RatQ.inv_pos RatQ.zero_lt_two
        have hqh : q * half < 0 := by
          have := RatQ.mul_lt_mul_of_pos_right hq hhalf; rwa [RatQ.zero_mul] at this
        have hsum : q * half + q * half = q := by
          rw [← RatQ.left_distrib]
          have h1 : half + half = 1 := by
            have : half + half = 2 * half := by
              rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
            rw [this, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)]
          rw [h1, RatQ.mul_one]
        exact ⟨q * half, q * half, Or.inl hqh, Or.inl hqh, hsum.symm⟩
      · -- q < a * (b + c), with a ≥ 0, b + c ≥ 0
        rcases RatQ.lt_or_ge 0 a with hap | haz
        · rcases x.open_up ha with ⟨a', haa', ha'⟩
          rcases y.open_up hb with ⟨b', hbb', hb'⟩
          rcases z.open_up hc with ⟨c', hcc', hc'⟩
          have ha'p : 0 < a' := RatQ.lt_trans hap haa'
          have hlt1 : q < a * b' + a * c' := by
            rw [← RatQ.left_distrib]
            exact RatQ.lt_trans hqlt (RatQ.mul_lt_mul_of_pos_left
              (hbc ▸ RatQ.add_lt_add hbb' hcc') hap)
          -- Shift so both terms are in cuts
          let d := (a * b' + a * c') + (-q)
          have hd : 0 < d := by
            have := RatQ.add_lt_add_right hlt1 (-q); rwa [RatQ.add_right_neg] at this
          refine ⟨a * b' + (-d), a * c', ?_, ?_, ?_⟩
          · rcases RatQ.lt_or_ge (a * b' + (-d)) 0 with hn | hp
            · exact Or.inl hn
            · have hb'0 : 0 ≤ b' := by
                rcases RatQ.lt_or_ge b' 0 with hbn | hbp
                · exfalso
                  have h1 : a * b' < 0 := by
                    have := RatQ.mul_lt_mul_of_pos_left hbn hap; rwa [RatQ.mul_zero] at this
                  have h2 : a * b' + (-d) < 0 := by
                    have := RatQ.add_lt_add h1 (by
                      have := RatQ.neg_lt_neg hd; simpa [show -(0 : RatQ) = 0 from rfl] using this)
                    rwa [RatQ.add_zero] at this
                  exact RatQ.not_lt_of_ge hp h2
                · exact hbp
              refine Or.inr ⟨a, b', ha0, hb'0, ha, hb', ?_⟩
              have := RatQ.add_lt_add_left (by
                have := RatQ.neg_lt_neg hd; simpa [show -(0 : RatQ) = 0 from rfl] using this) (a * b')
              rwa [RatQ.add_zero] at this
          · rcases RatQ.lt_or_ge (a * c') 0 with hn | hp
            · exact Or.inl hn
            · have hc'0 : 0 ≤ c' := by
                rcases RatQ.lt_or_ge c' 0 with hcn | hcp
                · exfalso
                  have h1 : a * c' < 0 := by
                    have := RatQ.mul_lt_mul_of_pos_left hcn hap; rwa [RatQ.mul_zero] at this
                  exact RatQ.not_lt_of_ge hp h1
                · exact hcp
              rcases z.open_up hc' with ⟨c'', hc'c'', hc''⟩
              have hc''0 : 0 < c'' := RatQ.lt_of_le_of_lt hc'0 hc'c''
              refine Or.inr ⟨a', c'', ha'p.1, hc''0.1, ha', hc'', ?_⟩
              have h1 : a * c' ≤ a' * c' := by
                rcases RatQ.lt_or_ge 0 c' with hcp' | hcz'
                · exact (RatQ.mul_lt_mul_of_pos_right haa' hcp').1
                · rw [RatQ.le_antisymm hcz' hc'0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
              exact RatQ.lt_of_le_of_lt h1 (RatQ.mul_lt_mul_of_pos_left hc'c'' ha'p)
          · -- q = (a*b' - d) + a*c'
            show q = a * b' + -((a * b' + a * c') + -q) + a * c'
            have h1 : (a * b' + -((a * b' + a * c') + -q) + a * c') + ((a * b' + a * c') + -q) =
                q + ((a * b' + a * c') + -q) := by
              have hl : a * b' + -((a * b' + a * c') + -q) + a * c' + ((a * b' + a * c') + -q) =
                  a * b' + a * c' := by
                calc a * b' + -((a * b' + a * c') + -q) + a * c' + ((a * b' + a * c') + -q)
                    = (a * b' + a * c') + (-((a * b' + a * c') + -q) + ((a * b' + a * c') + -q)) := by
                      rw [RatQ.add_assoc (a * b'), RatQ.add_comm (-((a * b' + a * c') + -q)) (a * c'),
                          ← RatQ.add_assoc (a * b'), RatQ.add_assoc (a * b' + a * c')]
                  _ = a * b' + a * c' := by rw [RatQ.add_left_neg, RatQ.add_zero]
              have hr : q + ((a * b' + a * c') + -q) = a * b' + a * c' := by
                rw [RatQ.add_comm q, RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
              rw [hl, hr]
            have h2 := congrArg (· + -((a * b' + a * c') + -q)) h1
            rw [RatQ.add_assoc (a * b' + -((a * b' + a * c') + -q) + a * c'), RatQ.add_right_neg,
                RatQ.add_zero, RatQ.add_assoc q, RatQ.add_right_neg, RatQ.add_zero] at h2
            exact h2.symm
        · -- a = 0, so q < 0
          have ha_eq : a = 0 := RatQ.le_antisymm haz ha0
          rw [ha_eq, RatQ.zero_mul] at hqlt
          let half := RatQ.inv 2
          have hhalf : 0 < half := RatQ.inv_pos RatQ.zero_lt_two
          have hqh : q * half < 0 := by
            have := RatQ.mul_lt_mul_of_pos_right hqlt hhalf; rwa [RatQ.zero_mul] at this
          have hsum : q * half + q * half = q := by
            rw [← RatQ.left_distrib]
            have h1 : half + half = 1 := by
              have : half + half = 2 * half := by
                rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
              rw [this, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)]
            rw [h1, RatQ.mul_one]
          exact ⟨q * half, q * half, Or.inl hqh, Or.inl hqh, hsum.symm⟩
    · rintro ⟨r1, r2, hr1, hr2, hq⟩
      rcases hr1 with hr1n | ⟨a1, b, ha10, hb0, ha1, hb, hr1lt⟩
      · rcases hr2 with hr2n | ⟨a2, c, ha20, hc0, ha2, hc, hr2lt⟩
        · exact Or.inl (hq ▸ by
            have := RatQ.add_lt_add hr1n hr2n; rwa [RatQ.add_zero] at this)
        · -- r1 < 0, r2 < a2 * c: pick b0 < 0 in y with -r1 > a2 * (-b0)
          rcases RatQ.lt_or_ge (r1 + r2) 0 with hqn | hqp
          · exact Or.inl (hq ▸ hqn)
          · rcases RatQ.lt_or_ge 0 a2 with ha2p | ha2z
            · let b0 := r1 * RatQ.inv a2
              have hb0n : b0 < 0 := by
                have := RatQ.mul_lt_mul_of_pos_right hr1n (RatQ.inv_pos ha2p)
                rwa [RatQ.zero_mul] at this
              have hb0y : y.cut b0 := hy b0 hb0n
              have hbc0 : 0 ≤ b0 + c := by
                have hmul : a2 * (b0 + c) = r1 + a2 * c := by
                  rw [RatQ.left_distrib]
                  congr 1
                  rw [RatQ.mul_comm a2, RatQ.mul_assoc,
                      RatQ.mul_comm (RatQ.inv a2) a2, RatQ.mul_inv_cancel (Ne.symm ha2p.2),
                      RatQ.mul_one]
                have hpos : 0 < a2 * (b0 + c) := by
                  rw [hmul]; exact RatQ.lt_of_le_of_lt hqp (RatQ.add_lt_add_left hr2lt r1)
                rcases RatQ.lt_or_ge (b0 + c) 0 with hn | hp
                · exfalso
                  have := RatQ.mul_lt_mul_of_pos_left hn ha2p
                  rw [RatQ.mul_zero] at this
                  exact RatQ.not_lt_of_ge this.1 hpos
                · exact hp
              refine Or.inr ⟨a2, b0 + c, ha20, hbc0, ha2, ⟨b0, c, hb0y, hc, rfl⟩, ?_⟩
              rw [hq, RatQ.left_distrib]
              have heq : a2 * b0 = r1 := by
                rw [RatQ.mul_comm a2, RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv a2) a2,
                    RatQ.mul_inv_cancel (Ne.symm ha2p.2), RatQ.mul_one]
              rw [heq]; exact RatQ.add_lt_add_left hr2lt r1
            · exfalso
              have ha2eq : a2 = 0 := RatQ.le_antisymm ha2z ha20
              rw [ha2eq, RatQ.zero_mul] at hr2lt
              have := RatQ.add_lt_add hr1n hr2lt; rw [RatQ.add_zero] at this
              exact RatQ.not_lt_of_ge hqp this
      · rcases hr2 with hr2n | ⟨a2, c, ha20, hc0, ha2, hc, hr2lt⟩
        · rcases RatQ.lt_or_ge (r1 + r2) 0 with hqn | hqp
          · exact Or.inl (hq ▸ hqn)
          · rcases RatQ.lt_or_ge 0 a1 with ha1p | ha1z
            · let c0 := r2 * RatQ.inv a1
              have hc0n : c0 < 0 := by
                have := RatQ.mul_lt_mul_of_pos_right hr2n (RatQ.inv_pos ha1p)
                rwa [RatQ.zero_mul] at this
              have hc0z : z.cut c0 := hz c0 hc0n
              have hbc0 : 0 ≤ b + c0 := by
                have hmul : a1 * (b + c0) = a1 * b + r2 := by
                  rw [RatQ.left_distrib]
                  congr 1
                  rw [RatQ.mul_comm a1, RatQ.mul_assoc,
                      RatQ.mul_comm (RatQ.inv a1) a1, RatQ.mul_inv_cancel (Ne.symm ha1p.2),
                      RatQ.mul_one]
                have hpos : 0 < a1 * (b + c0) := by
                  rw [hmul]; exact RatQ.lt_of_le_of_lt hqp (RatQ.add_lt_add_right hr1lt r2)
                rcases RatQ.lt_or_ge (b + c0) 0 with hn | hp
                · exfalso
                  have := RatQ.mul_lt_mul_of_pos_left hn ha1p
                  rw [RatQ.mul_zero] at this
                  exact RatQ.not_lt_of_ge this.1 hpos
                · exact hp
              refine Or.inr ⟨a1, b + c0, ha10, hbc0, ha1, ⟨b, c0, hb, hc0z, rfl⟩, ?_⟩
              rw [hq, RatQ.left_distrib]
              have heq : a1 * c0 = r2 := by
                rw [RatQ.mul_comm a1, RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv a1) a1,
                    RatQ.mul_inv_cancel (Ne.symm ha1p.2), RatQ.mul_one]
              rw [heq]; exact RatQ.add_lt_add_right hr1lt r2
            · exfalso
              have ha1eq : a1 = 0 := RatQ.le_antisymm ha1z ha10
              rw [ha1eq, RatQ.zero_mul] at hr1lt
              have := RatQ.add_lt_add hr1lt hr2n; rw [RatQ.add_zero] at this
              exact RatQ.not_lt_of_ge hqp this
        · -- Both nonnegative: take a = max(a1, a2)
          rcases RatQ.le_total a1 a2 with h12 | h21
          · refine Or.inr ⟨a2, b + c, ha20,
              by have h1 := RatQ.add_le_add_right hb0 c
                 rw [RatQ.zero_add] at h1
                 exact RatQ.le_trans hc0 h1,
              ha2, ⟨b, c, hb, hc, rfl⟩, ?_⟩
            rw [hq, RatQ.left_distrib]
            have h1 : a1 * b ≤ a2 * b := by
              rcases RatQ.lt_or_ge 0 b with hbp | hbz
              · rcases RatQ.lt_or_ge a1 a2 with hlt | hge
                · exact (RatQ.mul_lt_mul_of_pos_right hlt hbp).1
                · rw [RatQ.le_antisymm h12 hge]; exact RatQ.le_refl _
              · rw [RatQ.le_antisymm hbz hb0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
            exact RatQ.add_lt_add (RatQ.lt_of_lt_of_le hr1lt h1) hr2lt
          · refine Or.inr ⟨a1, b + c, ha10,
              by have := RatQ.add_le_add_right hb0 c
                 exact RatQ.le_trans hc0 (by rwa [RatQ.zero_add] at this),
              ha1, ⟨b, c, hb, hc, rfl⟩, ?_⟩
            rw [hq, RatQ.left_distrib]
            have h2 : a2 * c ≤ a1 * c := by
              rcases RatQ.lt_or_ge 0 c with hcp | hcz
              · rcases RatQ.lt_or_ge a2 a1 with hlt | hge
                · exact (RatQ.mul_lt_mul_of_pos_right hlt hcp).1
                · rw [RatQ.le_antisymm h21 hge]; exact RatQ.le_refl _
              · rw [RatQ.le_antisymm hcz hc0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
            exact RatQ.add_lt_add hr1lt (RatQ.lt_of_lt_of_le hr2lt h2)

theorem mul_eq_mulNonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y = mulNonneg x y hx hy := by
  change mul x y = mulNonneg x y hx hy
  unfold mul
  rw [dite_eq_left hx, dite_eq_left hy]

theorem mul_comm (x y : Real) : x * y = y * x := by
  change mul x y = mul y x
  unfold mul
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [dite_eq_left hx, dite_eq_left hy]; exact mulNonneg_comm hx hy
  · simp only [dite_eq_left hx, dite_eq_right hy]; congr 1; exact mulNonneg_comm hx _
  · simp only [dite_eq_right hx, dite_eq_left hy]; congr 1; exact mulNonneg_comm _ hy
  · simp only [dite_eq_right hx, dite_eq_right hy]; exact mulNonneg_comm _ _

theorem zero_mul (x : Real) : 0 * x = 0 := by
  change mul 0 x = 0; unfold mul
  rw [dite_eq_left (le_refl 0)]
  by_cases hx : 0 ≤ x
  · rw [dite_eq_left hx]; exact mulNonneg_zero_left hx
  · rw [dite_eq_right hx, mulNonneg_zero_left, neg_zero]

theorem mul_zero (x : Real) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  by_cases hx0 : x = 0
  · rw [hx0, neg_zero, zero_mul, neg_zero]
  · change mul (-x) y = -(mul x y); unfold mul
    by_cases hx : 0 ≤ x
    · have hnx : ¬(0 ≤ -x) := fun h => hx0 (le_antisymm (by have := neg_le_neg h; rwa [neg_neg, neg_zero] at this) hx)
      rw [dite_eq_right hnx, dite_eq_left hx]
      by_cases hy : 0 ≤ y
      · simp only [dite_eq_left hy, neg_neg]
      · simp only [dite_eq_right hy, neg_neg]
    · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
      rw [dite_eq_left hnx, dite_eq_right hx]
      by_cases hy : 0 ≤ y
      · simp only [dite_eq_left hy, neg_neg]
      · simp only [dite_eq_right hy]

theorem mul_neg (x y : Real) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem one_mul (x : Real) : 1 * x = x := by
  by_cases hx : 0 ≤ x
  · rw [mul_eq_mulNonneg zero_lt_one.1 hx]; exact mulNonneg_one_left hx
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have := mul_neg 1 (-x)
    rw [neg_neg, mul_eq_mulNonneg zero_lt_one.1 hnx, mulNonneg_one_left hnx, neg_neg] at this
    exact this

theorem mul_one (x : Real) : x * 1 = x := by rw [mul_comm, one_mul]

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [mul_eq_mulNonneg hx hy]; exact mulNonneg_nonneg hx hy

theorem mul_le_mul_of_nonneg_left {x y z : Real} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  have hdiff : 0 ≤ y - x := by
    have := add_le_add_right h (-x); rwa [add_right_neg] at this
  -- Prove z * x + z * (y - x) = z * y first via left_distrib_nonneg!
  -- Actually let's prove left_distrib first, then mul_le_mul_of_nonneg_left is 2 lines!
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := le_trans hx h
    rw [mul_eq_mulNonneg hz hx, mul_eq_mulNonneg hz hy]
    exact mulNonneg_le_mulNonneg (le_refl z) h
  · by_cases hy : 0 ≤ y
    · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
      have h1 : z * x ≤ 0 := by
        have := neg_le_neg (mul_nonneg hz hnx)
        rw [mul_neg, neg_neg, neg_zero] at this; exact this
      exact le_trans h1 (mul_nonneg hz hy)
    · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
      have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
      have h1 : z * (-y) ≤ z * (-x) := by
        rw [mul_eq_mulNonneg hz hny, mul_eq_mulNonneg hz hnx]
        exact mulNonneg_le_mulNonneg (le_refl z) (neg_le_neg h)
      rw [mul_neg, mul_neg] at h1
      have := neg_le_neg h1; rwa [neg_neg, neg_neg] at this

theorem mul_le_mul_of_nonneg_right {x y z : Real} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

private theorem mul_assoc_nonneg {x y z : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z = x * (y * z) := by
  rw [mul_eq_mulNonneg hx hy, mul_eq_mulNonneg (mulNonneg_nonneg hx hy) hz,
      mul_eq_mulNonneg hy hz, mul_eq_mulNonneg hx (mulNonneg_nonneg hy hz)]
  exact mulNonneg_assoc hx hy hz

theorem mul_assoc (x y z : Real) : x * y * z = x * (y * z) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · exact mul_assoc_nonneg hx hy hz
  · have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hx hy hnz
    rw [mul_neg, mul_neg, mul_neg] at h
    have := congrArg (- ·) h; rwa [neg_neg, neg_neg] at this
  · have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hx hny hz
    rw [mul_neg, neg_mul, neg_mul, mul_neg] at h
    have := congrArg (- ·) h; rwa [neg_neg, neg_neg] at this
  · have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hx hny hnz
    simp only [mul_neg, neg_mul, neg_neg] at h
    exact h
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hnx hy hz
    simp only [neg_mul] at h
    have := congrArg (- ·) h; rwa [neg_neg, neg_neg] at this
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hnx hy hnz
    simp only [mul_neg, neg_mul, neg_neg] at h
    exact h
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hnx hny hz
    simp only [mul_neg, neg_mul, neg_neg] at h
    exact h
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    have h := mul_assoc_nonneg hnx hny hnz
    simp only [mul_neg, neg_mul, neg_neg] at h
    have := congrArg (- ·) h; rwa [neg_neg, neg_neg] at this

private theorem left_distrib_nonneg {x : Real} (hx : 0 ≤ x) (y z : Real) :
    x * (y + z) = x * y + x * z := by
  have hpos : ∀ a b, 0 ≤ a → 0 ≤ b → x * (a + b) = x * a + x * b := fun a b ha hb => by
    rw [mul_eq_mulNonneg hx (by simpa [add_zero] using add_le_add ha hb),
        mul_eq_mulNonneg hx ha, mul_eq_mulNonneg hx hb]
    exact mulNonneg_add_left hx ha hb
  by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · exact hpos y z hy hz
  · have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    by_cases hyz : 0 ≤ y + z
    · have h1 : x * y = x * (y + z) + x * (-z) := by
        have := hpos (y + z) (-z) hyz hnz
        rwa [add_assoc, add_right_neg, add_zero] at this
      rw [mul_neg] at h1
      have h2 := congrArg (· + x * z) h1
      rw [add_assoc, add_left_neg, add_zero] at h2
      exact h2.symm
    · have hnyz : 0 ≤ -(y + z) := by have := neg_le_neg ((lt_or_ge (y + z) 0).resolve_right hyz).1; rwa [neg_zero] at this
      have h1 : x * (-z) = x * (-(y + z)) + x * y := by
        have := hpos (-(y + z)) y hnyz hy
        have hsum : -(y + z) + y = -z := by
          rw [neg_add, add_comm (-y) (-z), add_assoc, add_left_neg, add_zero]
        rwa [hsum] at this
      rw [mul_neg, mul_neg] at h1
      have h2 := congrArg (x * (y + z) + · + x * z) h1
      have hl : x * (y + z) + -(x * z) + x * z = x * (y + z) := by
        rw [add_assoc, add_left_neg, add_zero]
      have hr : x * (y + z) + (-(x * (y + z)) + x * y) + x * z = x * y + x * z := by
        rw [← add_assoc (x * (y + z)), add_right_neg, zero_add]
      rw [hl, hr] at h2; exact h2
  · rw [add_comm y z, add_comm (x * y) (x * z)]
    have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    by_cases hzy : 0 ≤ z + y
    · have h1 : x * z = x * (z + y) + x * (-y) := by
        have := hpos (z + y) (-y) hzy hny
        rwa [add_assoc, add_right_neg, add_zero] at this
      rw [mul_neg] at h1
      have h2 := congrArg (· + x * y) h1
      rw [add_assoc, add_left_neg, add_zero] at h2
      exact h2.symm
    · have hnzy : 0 ≤ -(z + y) := by have := neg_le_neg ((lt_or_ge (z + y) 0).resolve_right hzy).1; rwa [neg_zero] at this
      have h1 : x * (-y) = x * (-(z + y)) + x * z := by
        have := hpos (-(z + y)) z hnzy hz
        have hsum : -(z + y) + z = -y := by
          rw [neg_add, add_comm (-z) (-y), add_assoc, add_left_neg, add_zero]
        rwa [hsum] at this
      rw [mul_neg, mul_neg] at h1
      have h2 := congrArg (x * (z + y) + · + x * y) h1
      have hl : x * (z + y) + -(x * y) + x * y = x * (z + y) := by
        rw [add_assoc, add_left_neg, add_zero]
      have hr : x * (z + y) + (-(x * (z + y)) + x * z) + x * y = x * z + x * y := by
        rw [← add_assoc (x * (z + y)), add_right_neg, zero_add]
      rw [hl, hr] at h2; exact h2
  · have hny : 0 ≤ -y := by have := neg_le_neg ((lt_or_ge y 0).resolve_right hy).1; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg ((lt_or_ge z 0).resolve_right hz).1; rwa [neg_zero] at this
    have h1 := hpos (-y) (-z) hny hnz
    rw [← neg_add, mul_neg, mul_neg, mul_neg, ← neg_add] at h1
    have := congrArg (- ·) h1; rwa [neg_neg, neg_neg] at this

theorem left_distrib (x y z : Real) : x * (y + z) = x * y + x * z := by
  by_cases hx : 0 ≤ x
  · exact left_distrib_nonneg hx y z
  · have hnx : 0 ≤ -x := by have := neg_le_neg ((lt_or_ge x 0).resolve_right hx).1; rwa [neg_zero] at this
    have h1 := left_distrib_nonneg hnx y z
    rw [neg_mul, neg_mul, neg_mul, ← neg_add] at h1
    have := congrArg (- ·) h1; rwa [neg_neg, neg_neg] at this

theorem right_distrib (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

-- Multiplicative inverse for positive reals, then all reals
def invPos (x : Real) (hx : 0 < x) : Real where
  cut q := q ≤ 0 ∨ ∃ r : RatQ, 0 < r ∧ ¬x.cut r ∧ q * r < 1
  nonempty := ⟨0, Or.inl (RatQ.le_refl 0)⟩
  proper := by
    rcases lt_iff_exists_rat.mp hx with ⟨a, ha, ha0⟩
    rcases x.open_up ha with ⟨a', haa', ha'⟩
    have ha0' : (0 : RatQ) ≤ a := by
      rcases RatQ.lt_or_ge a 0 with hn | hp
      · exfalso; exact ha0 hn
      · exact hp
    have ha'p : 0 < a' := RatQ.lt_of_le_of_lt ha0' haa'
    refine ⟨RatQ.inv a', fun h => ?_⟩
    rcases h with hle | ⟨r, hr0, hnr, hlt⟩
    · exact RatQ.not_lt_of_ge hle (RatQ.inv_pos ha'p)
    · have ha'r : a' < r := cut_lt_not_cut ha' hnr
      have h1 : (1 : RatQ) < RatQ.inv a' * r := by
        have := RatQ.mul_lt_mul_of_pos_left ha'r (RatQ.inv_pos ha'p)
        rwa [RatQ.mul_comm (RatQ.inv a') a', RatQ.mul_inv_cancel (Ne.symm ha'p.2)] at this
      exact RatQ.not_lt_of_ge h1.1 hlt
  lower {p q} hpq hq := by
    rcases hq with hq0 | ⟨r, hr0, hnr, hlt⟩
    · exact Or.inl (RatQ.le_trans hpq.1 hq0)
    · exact Or.inr ⟨r, hr0, hnr, RatQ.lt_trans (RatQ.mul_lt_mul_of_pos_right hpq hr0) hlt⟩
  open_up {p} hp := by
    rcases hp with hp0 | ⟨r, hr0, hnr, hlt⟩
    · rcases x.proper with ⟨r, hnr⟩
      have hr0 : 0 < r := by
        rcases lt_iff_exists_rat.mp hx with ⟨a, ha, ha0⟩
        rcases x.open_up ha with ⟨a', haa', ha'⟩
        have ha0' : (0 : RatQ) ≤ a := by
          rcases RatQ.lt_or_ge a 0 with hn | hp'
          · exfalso; exact ha0 hn
          · exact hp'
        exact RatQ.lt_trans (RatQ.lt_of_le_of_lt ha0' haa') (cut_lt_not_cut ha' hnr)
      let half := RatQ.inv 2
      have hhalf : 0 < half := RatQ.inv_pos RatQ.zero_lt_two
      have hhalf1 : half < 1 := by
        have h1 : (1 : RatQ) < 2 := by
          rw [RatQ.two_eq_one_add_one]
          have := RatQ.add_lt_add_left RatQ.zero_lt_one 1; rwa [RatQ.add_zero] at this
        have := RatQ.mul_lt_mul_of_pos_right h1 hhalf
        rwa [RatQ.one_mul, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)] at this
      refine ⟨half * RatQ.inv r, RatQ.lt_of_le_of_lt hp0 (RatQ.mul_pos hhalf (RatQ.inv_pos hr0)),
        Or.inr ⟨r, hr0, hnr, ?_⟩⟩
      rwa [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv r) r,
           RatQ.mul_inv_cancel (Ne.symm hr0.2), RatQ.mul_one]
    · rcases RatQ.dense hlt with ⟨m, hpm, hm1⟩
      refine ⟨m * RatQ.inv r, ?_, Or.inr ⟨r, hr0, hnr, ?_⟩⟩
      · have := RatQ.mul_lt_mul_of_pos_right hpm (RatQ.inv_pos hr0)
        rwa [RatQ.mul_assoc, RatQ.mul_inv_cancel (Ne.symm hr0.2), RatQ.mul_one] at this
      · rwa [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv r) r,
             RatQ.mul_inv_cancel (Ne.symm hr0.2), RatQ.mul_one]

theorem invPos_pos {x : Real} (hx : 0 < x) : 0 < invPos x hx := by
  rw [lt_iff_exists_rat]
  exact ⟨0, Or.inl (RatQ.le_refl 0), fun h => h.2 rfl⟩

theorem mul_invPos_cancel {x : Real} (hx : 0 < x) : x * invPos x hx = 1 := by
  rw [mul_eq_mulNonneg hx.1 (invPos_pos hx).1]
  apply ext; intro q
  constructor
  · rintro (hqn | ⟨a, b, ha0, hb0, ha, hb, hqlt⟩)
    · exact RatQ.lt_trans hqn RatQ.zero_lt_one
    · rcases hb with hb0' | ⟨r, hr0, hnr, hbr1⟩
      · have hbeq : b = 0 := RatQ.le_antisymm hb0' hb0
        rw [hbeq, RatQ.mul_zero] at hqlt
        exact RatQ.lt_trans hqlt RatQ.zero_lt_one
      · have har : a < r := cut_lt_not_cut ha hnr
        have hab1 : a * b ≤ r * b := by
          rcases RatQ.lt_or_ge 0 b with hbp | hbz
          · exact (RatQ.mul_lt_mul_of_pos_right har hbp).1
          · rw [RatQ.le_antisymm hbz hb0, RatQ.mul_zero, RatQ.mul_zero]; exact RatQ.le_refl 0
        rw [RatQ.mul_comm r b] at hab1
        exact RatQ.lt_trans (RatQ.lt_of_lt_of_le hqlt hab1) hbr1
  · intro hq1
    rcases RatQ.lt_or_ge q 0 with hqn | hqp
    · exact Or.inl hqn
    · -- 0 ≤ q < 1: find a ∈ x, r ∉ x with q < a / r (using rat_gap!)
      rcases lt_iff_exists_rat.mp hx with ⟨a0, ha0, hna0⟩
      rcases x.open_up ha0 with ⟨a1, ha01, ha1⟩
      have ha0_nn : (0 : RatQ) ≤ a0 := by
        rcases RatQ.lt_or_ge a0 0 with hn | hp
        · exfalso; exact hna0 hn
        · exact hp
      have ha1p : 0 < a1 := RatQ.lt_of_le_of_lt ha0_nn ha01
      have h1mq : 0 < 1 + (-q) := by
        have := RatQ.add_lt_add_right hq1 (-q); rwa [RatQ.add_right_neg] at this
      -- Pick eps = (1 - q) * a1 / 2 > 0
      let eps := (1 + (-q)) * a1 * RatQ.inv 2
      have heps : 0 < eps :=
        RatQ.mul_pos (RatQ.mul_pos h1mq ha1p) (RatQ.inv_pos RatQ.zero_lt_two)
      rcases rat_gap x heps with ⟨a, ha, hna⟩
      have hap : 0 < a := by
        -- Wait: a might be ≤ a1, so ensure a ≥ a1 by noting if a < a1 then a + eps could be < a1 + eps...
        -- Actually if a < a1 we can't guarantee a > 0, UNLESS we use a' = max(a, a1)? No, a' + eps might be in x!
        -- Wait: if ¬x.cut(a + eps) and x.cut a1, then a1 < a + eps!
        have ha1lt : a1 < a + eps := cut_lt_not_cut ha1 hna
        -- And eps = (1 - q) * a1 / 2 < a1 (since 1 - q ≤ 1 so (1-q)/2 < 1)!
        have heps_lt : eps < a1 := by
          have h1mq_le : 1 + (-q) ≤ 1 := by
            have hnq : -q ≤ 0 := by
              have := RatQ.neg_le_neg hqp; simpa [show -(0 : RatQ) = 0 from rfl] using this
            have := RatQ.add_le_add_right hnq 1; rwa [RatQ.zero_add, RatQ.add_comm] at this
          have hhalf1 : RatQ.inv 2 < 1 := by
            have h1 : (1 : RatQ) < 2 := by
              rw [RatQ.two_eq_one_add_one]
              have := RatQ.add_lt_add_left RatQ.zero_lt_one 1; rwa [RatQ.add_zero] at this
            have := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos RatQ.zero_lt_two)
            rwa [RatQ.one_mul, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)] at this
          have hstep1 : (1 + (-q)) * a1 ≤ 1 * a1 := by
            rcases RatQ.lt_or_ge (1 + (-q)) 1 with hlt | hge
            · exact (RatQ.mul_lt_mul_of_pos_right hlt ha1p).1
            · rw [RatQ.le_antisymm h1mq_le hge]; exact RatQ.le_refl _
          rw [RatQ.one_mul] at hstep1
          have hstep2 : (1 + (-q)) * a1 * RatQ.inv 2 < a1 * 1 :=
            RatQ.lt_of_le_of_lt (by
              rcases RatQ.lt_or_ge ((1 + (-q)) * a1) a1 with hlt | hge
              · exact (RatQ.mul_lt_mul_of_pos_right hlt (RatQ.inv_pos RatQ.zero_lt_two)).1
              · rw [RatQ.le_antisymm hstep1 hge]; exact RatQ.le_refl _)
              (RatQ.mul_lt_mul_of_pos_left hhalf1 ha1p)
          rwa [RatQ.mul_one] at hstep2
        have := RatQ.add_lt_add_right (RatQ.lt_trans heps_lt ha1lt) (-eps)
        rwa [RatQ.add_right_neg, RatQ.add_assoc, RatQ.add_right_neg, RatQ.add_zero] at this
      -- Now r = a + eps > 0, ¬x.cut r, and q * r < a!
      let r := a + eps
      have hrp : 0 < r := RatQ.lt_trans hap (by
        have := RatQ.add_lt_add_left heps a; rwa [RatQ.add_zero] at this)
      have hqra : q * r < a := by
        -- q * (a + eps) < a ⇔ q * eps < (1 - q) * a
        -- We have eps = (1 - q) * a1 / 2 and a1 < a + eps!
        -- Wait: q * r = q * a + q * eps ≤ q * a + eps = q * a + (1-q)*a1/2
        -- Wait: we need q * r < a ⇔ q * eps < (1 - q) * a!
        -- Since a1 < a + eps and eps < a1/2 (as 1 - q ≤ 1), we have a1 / 2 < a, so (1-q)*a1/2 < (1-q)*a!
        -- AND q * eps ≤ 1 * eps = (1-q)*a1/2 < (1-q)*a!!
        have h1mq_le : 1 + (-q) ≤ 1 := by
          have hnq : -q ≤ 0 := by
            have := RatQ.neg_le_neg hqp; simpa [show -(0 : RatQ) = 0 from rfl] using this
          have := RatQ.add_le_add_right hnq 1; rwa [RatQ.zero_add, RatQ.add_comm] at this
        have ha1lt : a1 < a + eps := cut_lt_not_cut ha1 hna
        have heps_le : eps ≤ a1 * RatQ.inv 2 := by
          have hstep1 : (1 + (-q)) * a1 ≤ a1 := by
            rcases RatQ.lt_or_ge (1 + (-q)) 1 with hlt | hge
            · have hlt' := RatQ.mul_lt_mul_of_pos_right hlt ha1p
              rw [RatQ.one_mul] at hlt'; exact hlt'.1
            · rw [RatQ.le_antisymm h1mq_le hge, RatQ.one_mul]; exact RatQ.le_refl _
          show (1 + (-q)) * a1 * RatQ.inv 2 ≤ a1 * RatQ.inv 2
          rcases RatQ.lt_or_ge ((1 + (-q)) * a1) a1 with hlt | hge
          · exact (RatQ.mul_lt_mul_of_pos_right hlt (RatQ.inv_pos RatQ.zero_lt_two)).1
          · rw [RatQ.le_antisymm hstep1 hge]; exact RatQ.le_refl _
        have ha1half : a1 * RatQ.inv 2 < a := by
          have hsum : a1 * RatQ.inv 2 + a1 * RatQ.inv 2 = a1 := by
            rw [← RatQ.left_distrib]
            have h1 : RatQ.inv 2 + RatQ.inv 2 = 1 := by
              have : RatQ.inv 2 + RatQ.inv 2 = 2 * RatQ.inv 2 := by
                rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
              rw [this, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)]
            rw [h1, RatQ.mul_one]
          have h1 : a1 * RatQ.inv 2 + eps < a + eps :=
            RatQ.lt_of_le_of_lt (by
              have hle' := RatQ.add_le_add_right heps_le (a1 * RatQ.inv 2)
              rw [RatQ.add_comm eps (a1 * RatQ.inv 2), hsum] at hle'
              exact hle') ha1lt
          have := RatQ.add_lt_add_right h1 (-eps)
          rwa [RatQ.add_assoc, RatQ.add_right_neg, RatQ.add_zero,
               RatQ.add_assoc, RatQ.add_right_neg, RatQ.add_zero] at this
        have hqeps_lt : q * eps < (1 + (-q)) * a := by
          have h1 : q * eps < 1 * eps := RatQ.mul_lt_mul_of_pos_right hq1 heps
          rw [RatQ.one_mul] at h1
          have h2 : eps < (1 + (-q)) * a := by
            show (1 + (-q)) * a1 * RatQ.inv 2 < (1 + (-q)) * a
            rw [RatQ.mul_assoc]
            exact RatQ.mul_lt_mul_of_pos_left ha1half h1mq
          exact RatQ.lt_trans h1 h2
        have hstep := RatQ.add_lt_add_left hqeps_lt (q * a)
        rw [← RatQ.left_distrib] at hstep
        have hrhs : q * a + (1 + (-q)) * a = a := by
          rw [← RatQ.right_distrib, RatQ.add_comm 1 (-q), ← RatQ.add_assoc,
              RatQ.add_right_neg, RatQ.zero_add, RatQ.one_mul]
        rwa [hrhs] at hstep
      -- Choose b strictly between q / a and 1 / r
      have hlt_b : q * RatQ.inv a < RatQ.inv r := by
        have h1 := RatQ.mul_lt_mul_of_pos_right hqra (RatQ.mul_pos (RatQ.inv_pos hap) (RatQ.inv_pos hrp))
        have hl : q * r * (RatQ.inv a * RatQ.inv r) = q * RatQ.inv a := by
          calc q * r * (RatQ.inv a * RatQ.inv r)
              = (q * RatQ.inv a) * (r * RatQ.inv r) := by
                rw [RatQ.mul_assoc, RatQ.mul_comm r (RatQ.inv a * RatQ.inv r),
                    ← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.mul_assoc (q * RatQ.inv a),
                    RatQ.mul_comm (RatQ.inv r) r]
            _ = q * RatQ.inv a := by rw [RatQ.mul_inv_cancel (Ne.symm hrp.2), RatQ.mul_one]
        have hr' : a * (RatQ.inv a * RatQ.inv r) = RatQ.inv r := by
          rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel (Ne.symm hap.2), RatQ.one_mul]
        rwa [hl, hr'] at h1
      rcases RatQ.dense hlt_b with ⟨b, hqb, hbr⟩
      have hb0 : 0 ≤ b := RatQ.le_trans (RatQ.mul_nonneg hqp (RatQ.inv_pos hap).1) hqb.1
      refine Or.inr ⟨a, b, hap.1, hb0, ha, Or.inr ⟨r, hrp, hna, ?_⟩, ?_⟩
      · have := RatQ.mul_lt_mul_of_pos_right hbr hrp
        rwa [RatQ.mul_comm (RatQ.inv r) r, RatQ.mul_inv_cancel (Ne.symm hrp.2)] at this
      · have := RatQ.mul_lt_mul_of_pos_right hqb hap
        rwa [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv a) a,
             RatQ.mul_inv_cancel (Ne.symm hap.2), RatQ.mul_one, RatQ.mul_comm b a] at this

noncomputable def inv (x : Real) : Real :=
  if hx : 0 < x then invPos x hx
  else if hx' : 0 < -x then -(invPos (-x) hx')
  else 0

theorem mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * inv x = 1 := by
  unfold inv
  by_cases h1 : 0 < x
  · rw [dite_eq_left h1]; exact mul_invPos_cancel h1
  · have h2 : 0 < -x := by
      have hle : x ≤ 0 := (lt_or_ge 0 x).resolve_left h1
      refine ⟨by have := neg_le_neg hle; rwa [neg_zero] at this, fun heq => hx ?_⟩
      have := congrArg (- ·) heq; rw [neg_zero, neg_neg] at this; exact this.symm
    rw [dite_eq_right h1, dite_eq_left h2, mul_neg, ← neg_mul]
    exact mul_invPos_cancel h2

theorem inv_pos {x : Real} (hx : 0 < x) : 0 < inv x := by
  unfold inv; rw [dite_eq_left hx]; exact invPos_pos hx

noncomputable def max (x y : Real) : Real := if x ≤ y then y else x
noncomputable def min (x y : Real) : Real := if x ≤ y then x else y

theorem le_max_left (x y : Real) : x ≤ max x y := by
  unfold max; split
  · assumption
  · exact le_refl x

theorem le_max_right (x y : Real) : y ≤ max x y := by
  unfold max; split
  · exact le_refl y
  · rename_i h; exact ((lt_or_ge y x).resolve_right h).1

theorem max_le {x y z : Real} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z := by
  unfold max; split
  · exact hy
  · exact hx

theorem abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x := by
  unfold abs; rw [ite_eq_left hx]

theorem abs_of_neg {x : Real} (hx : x < 0) : abs x = -x := by
  unfold abs; rw [ite_eq_right (fun h => not_lt_of_ge h hx)]

theorem le_abs_self (x : Real) : x ≤ abs x := by
  unfold abs; split
  · exact le_refl x
  · rename_i h
    have hx : x ≤ 0 := ((lt_or_ge x 0).resolve_right h).1
    exact le_trans hx (by have := neg_le_neg hx; rwa [neg_zero] at this)

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  unfold abs; split
  · rename_i h
    exact le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) h
  · exact le_refl (-x)

theorem abs_le {x y : Real} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    exact ⟨by have := neg_le_neg (le_trans (neg_le_abs_self x) h); rwa [neg_neg] at this,
           le_trans (le_abs_self x) h⟩
  · rintro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_neg (x : Real) : abs (-x) = abs x := by
  apply le_antisymm
  · rw [abs_le]
    exact ⟨neg_le_neg (le_abs_self x), neg_le_abs_self x⟩
  · rw [abs_le]
    exact ⟨neg_le_neg (le_abs_self (-x)) |> fun h => by rwa [neg_neg] at h,
           by have h := neg_le_abs_self (-x); rwa [neg_neg] at h⟩

theorem abs_add (x y : Real) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    exact add_le_add (by have := neg_le_neg (neg_le_abs_self x); rwa [neg_neg] at this)
                     (by have := neg_le_neg (neg_le_abs_self y); rwa [neg_neg] at this)
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_mul (x y : Real) : abs (x * y) = abs x * abs y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hy' : y < 0 := (lt_or_ge y 0).resolve_right hy
    have hny : 0 ≤ -y := by have := neg_le_neg hy'.1; rwa [neg_zero] at this
    rw [abs_of_nonneg hx, abs_of_neg hy', mul_neg]
    have hxy : x * y ≤ 0 := by
      have := neg_le_neg (mul_nonneg hx hny); rwa [mul_neg, neg_neg, neg_zero] at this
    rw [← abs_neg, abs_of_nonneg (by have := neg_le_neg hxy; rwa [neg_zero] at this)]
  · have hx' : x < 0 := (lt_or_ge x 0).resolve_right hx
    have hnx : 0 ≤ -x := by have := neg_le_neg hx'.1; rwa [neg_zero] at this
    rw [abs_of_neg hx', abs_of_nonneg hy, neg_mul]
    have hxy : x * y ≤ 0 := by
      have := neg_le_neg (mul_nonneg hnx hy); rwa [neg_mul, neg_neg, neg_zero] at this
    rw [← abs_neg, abs_of_nonneg (by have := neg_le_neg hxy; rwa [neg_zero] at this)]
  · have hx' : x < 0 := (lt_or_ge x 0).resolve_right hx
    have hy' : y < 0 := (lt_or_ge y 0).resolve_right hy
    have hnx : 0 ≤ -x := by have := neg_le_neg hx'.1; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg hy'.1; rwa [neg_zero] at this
    rw [abs_of_neg hx', abs_of_neg hy']
    have hxy : (-x) * (-y) = x * y := by rw [neg_mul, mul_neg, neg_neg]
    rw [hxy, abs_of_nonneg (hxy ▸ mul_nonneg hnx hny)]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < ofNat n := by
  rw [lt_iff_exists_rat]
  refine ⟨0, ?_, fun h => h.2 rfl⟩
  show (0 : RatQ) < RatQ.ofNat n
  apply (RatQ.lt_iff_ltPair ⟨0, 1, by omega⟩ ⟨Int.ofNat n, 1, by omega⟩).mpr
  change (0 : Int) * 1 < (n : Int) * 1; omega

theorem half_pos {eps : Real} (heps : 0 < eps) : 0 < eps * inv 2 := by
  have h2 : (0 : Real) < 2 := ofNat_pos (n := 2) (by omega)
  have hinv : 0 < inv 2 := inv_pos h2
  have hnn : 0 ≤ eps * inv 2 := mul_nonneg heps.1 hinv.1
  refine ⟨hnn, fun heq => heps.2 ?_⟩
  have h1 := congrArg (· * 2) heq
  rw [zero_mul, mul_assoc, mul_comm (inv 2) 2, mul_inv_cancel (Ne.symm h2.2), mul_one] at h1
  exact h1

theorem half_add_half (x : Real) : x * inv 2 + x * inv 2 = x := by
  have h2 : (2 : Real) = 1 + 1 := by
    apply ext; intro q
    show q < 2 ↔ ∃ a b, a < 1 ∧ b < 1 ∧ q = a + b
    constructor
    · intro hq
      let half := RatQ.inv 2
      have hhalf : 0 < half := RatQ.inv_pos RatQ.zero_lt_two
      have hqh : q * half < 1 := by
        have := RatQ.mul_lt_mul_of_pos_right hq hhalf
        rwa [RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)] at this
      have hsum : q * half + q * half = q := by
        rw [← RatQ.left_distrib]
        have h1 : half + half = 1 := by
          have : half + half = 2 * half := by
            rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
          rw [this, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)]
        rw [h1, RatQ.mul_one]
      exact ⟨q * half, q * half, hqh, hqh, hsum.symm⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      rw [RatQ.two_eq_one_add_one]
      exact RatQ.add_lt_add ha hb
  rw [← left_distrib]
  have h2ne : (2 : Real) ≠ 0 := Ne.symm (ofNat_pos (n := 2) (by omega)).2
  have h1 : inv 2 + inv 2 = 1 := by
    have : inv 2 + inv 2 = 2 * inv 2 := by rw [h2, right_distrib, one_mul]
    rw [this, mul_inv_cancel h2ne]
  rw [h1, mul_one]

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun heq => hx.2 ?_⟩
  have h1 := congrArg (· * inv y) heq
  rw [zero_mul, mul_assoc, mul_inv_cancel (Ne.symm hy.2), mul_one] at h1
  exact h1

theorem mul_lt_mul_of_pos_left {x y z : Real} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  have hdiff : 0 < y - x := by
    have := add_lt_add_right h (-x); rwa [add_right_neg] at this
  have hprod : 0 < z * (y - x) := mul_pos hz hdiff
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hprod
  have := add_lt_add_right hprod (z * x)
  rwa [zero_add, add_assoc, add_left_neg, add_zero] at this

theorem mul_lt_mul_of_pos_right {x y z : Real} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_lt_mul_of_pos_left h hz

end Real

-- ============================================================================
-- SECTION 4C: LINEARITY AND MONOTONICITY OF ULTRAFILTER LIMITS
-- ============================================================================

section UltrafilterLin

universe u

theorem ulim_const {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    (c m M : Real) (hm : ∀ _ : I, m ≤ c) (hM : ∀ _ : I, c ≤ M) :
    ulim U hU (fun _ => c) m M hm hM = c :=
  Real.le_antisymm
    (ulim_le_of_mem (U.upward (fun _ _ => Real.le_refl c) U.univ_mem))
    (ulim_ge_of_mem (U.upward (fun _ _ => Real.le_refl c) U.univ_mem))

theorem ulim_le_ulim {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f g : I → Real} {mf Mf mg Mg : Real} {hmf hMf hmg hMg}
    (hle : ∀ i, f i ≤ g i) :
    ulim U hU f mf Mf hmf hMf ≤ ulim U hU g mg Mg hmg hMg := by
  apply Real.sSup_le
  intro r hr
  exact Real.le_sSup (U.upward (fun i h => Real.le_trans h (hle i)) hr)

theorem ulim_add {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    {f g : I → Real} {mf Mf mg Mg : Real} {hmf hMf hmg hMg}
    {m M : Real} {hm hM} :
    ulim U hU (fun i => f i + g i) m M hm hM =
    ulim U hU f mf Mf hmf hMf + ulim U hU g mg Mg hmg hMg := by
  let Lf := ulim U hU f mf Mf hmf hMf
  let Lg := ulim U hU g mg Mg hmg hMg
  let Lfg := ulim U hU (fun i => f i + g i) m M hm hM
  apply Real.le_antisymm
  · apply Real.le_of_forall_pos_le_add; intro eps heps
    have he2 : 0 < eps * Real.inv 2 := Real.half_pos heps
    have hf := ulim_mem_lt (f := f) (hm := hmf) (hM := hMf) (r := Lf + eps * Real.inv 2) (by
      have := Real.add_lt_add_left he2 Lf; rwa [Real.add_zero] at this)
    have hg := ulim_mem_lt (f := g) (hm := hmg) (hM := hMg) (r := Lg + eps * Real.inv 2) (by
      have := Real.add_lt_add_left he2 Lg; rwa [Real.add_zero] at this)
    have hboth := U.inter_mem hf hg
    have hle : U.sets (fun i => f i + g i ≤ (Lf + Lg) + eps) :=
      U.upward (fun i ⟨h1, h2⟩ => by
        have h3 := Real.add_le_add h1 h2
        have hsum : (Lf + eps * Real.inv 2) + (Lg + eps * Real.inv 2) = (Lf + Lg) + eps := by
          calc (Lf + eps * Real.inv 2) + (Lg + eps * Real.inv 2)
              = (Lf + Lg) + (eps * Real.inv 2 + eps * Real.inv 2) := by
                rw [Real.add_assoc, ← Real.add_assoc (eps * Real.inv 2),
                    Real.add_comm (eps * Real.inv 2) Lg, Real.add_assoc Lg, ← Real.add_assoc]
            _ = (Lf + Lg) + eps := by rw [Real.half_add_half]
        rwa [hsum] at h3) hboth
    exact ulim_le_of_mem hle
  · apply Real.le_of_forall_pos_le_add; intro eps heps
    have he2 : 0 < eps * Real.inv 2 := Real.half_pos heps
    have hf := ulim_mem_gt (f := f) (hm := hmf) (hM := hMf) (r := Lf - eps * Real.inv 2) (by
      have := Real.add_lt_add_left (Real.neg_lt_neg he2) Lf
      rwa [Real.neg_zero, Real.add_zero] at this)
    have hg := ulim_mem_gt (f := g) (hm := hmg) (hM := hMg) (r := Lg - eps * Real.inv 2) (by
      have := Real.add_lt_add_left (Real.neg_lt_neg he2) Lg
      rwa [Real.neg_zero, Real.add_zero] at this)
    have hboth := U.inter_mem hf hg
    have hge : U.sets (fun i => (Lf + Lg) - eps ≤ f i + g i) :=
      U.upward (fun i ⟨h1, h2⟩ => by
        have h3 := Real.add_le_add h1 h2
        have hsum : (Lf - eps * Real.inv 2) + (Lg - eps * Real.inv 2) = (Lf + Lg) - eps := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
          calc (Lf + -(eps * Real.inv 2)) + (Lg + -(eps * Real.inv 2))
              = (Lf + Lg) + (-(eps * Real.inv 2) + -(eps * Real.inv 2)) := by
                rw [Real.add_assoc, ← Real.add_assoc (-(eps * Real.inv 2)),
                    Real.add_comm (-(eps * Real.inv 2)) Lg, Real.add_assoc Lg, ← Real.add_assoc]
            _ = (Lf + Lg) + -eps := by rw [← Real.neg_add, Real.half_add_half]
        rwa [hsum] at h3) hboth
    have hle' : (Lf + Lg) - eps ≤ Lfg := ulim_ge_of_mem hge
    have := Real.add_le_add_right hle' eps
    rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this

theorem ulim_smul {I : Type u} {U : Filter I} {hU : IsUltrafilter U}
    (c : Real) {f : I → Real} {mf Mf m M : Real} {hmf hMf hm hM} :
    ulim U hU (fun i => c * f i) m M hm hM = c * ulim U hU f mf Mf hmf hMf := by
  let Lf := ulim U hU f mf Mf hmf hMf
  by_cases hc : 0 < c
  · apply Real.le_antisymm
    · apply Real.le_of_forall_pos_le_add; intro eps heps
      have hdelta : 0 < eps * Real.inv c := Real.mul_pos heps (Real.inv_pos hc)
      have hf := ulim_mem_lt (f := f) (hm := hmf) (hM := hMf) (r := Lf + eps * Real.inv c) (by
        have := Real.add_lt_add_left hdelta Lf; rwa [Real.add_zero] at this)
      apply ulim_le_of_mem
      exact U.upward (fun i hi => by
        have := Real.mul_le_mul_of_nonneg_left hi hc.1
        rw [Real.left_distrib, Real.mul_comm c (eps * Real.inv c), Real.mul_assoc,
            Real.mul_comm (Real.inv c) c, Real.mul_inv_cancel (Ne.symm hc.2), Real.mul_one] at this
        exact this) hf
    · apply Real.le_of_forall_pos_le_add; intro eps heps
      have hdelta : 0 < eps * Real.inv c := Real.mul_pos heps (Real.inv_pos hc)
      have hf := ulim_mem_gt (f := f) (hm := hmf) (hM := hMf) (r := Lf - eps * Real.inv c) (by
        have := Real.add_lt_add_left (Real.neg_lt_neg hdelta) Lf
        rwa [Real.neg_zero, Real.add_zero] at this)
      have hge : c * Lf - eps ≤ ulim U hU (fun i => c * f i) m M hm hM := by
        apply ulim_ge_of_mem
        exact U.upward (fun i hi => by
          have := Real.mul_le_mul_of_nonneg_left hi hc.1
          rw [Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg,
              Real.mul_comm c (eps * Real.inv c), Real.mul_assoc,
              Real.mul_comm (Real.inv c) c, Real.mul_inv_cancel (Ne.symm hc.2), Real.mul_one] at this
          exact this) hf
      have := Real.add_le_add_right hge eps
      rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
  · by_cases hc0 : c = 0
    · subst hc0
      have hfn : (fun i => (0 : Real) * f i) = fun _ => 0 := funext fun _ => Real.zero_mul _
      rw [Real.zero_mul]
      exact Real.le_antisymm
        (ulim_le_of_mem (U.upward (fun i _ => by rw [Real.zero_mul]; exact Real.le_refl 0) U.univ_mem))
        (ulim_ge_of_mem (U.upward (fun i _ => by rw [Real.zero_mul]; exact Real.le_refl 0) U.univ_mem))
    · have hnc : 0 < -c := by
        have hle : c ≤ 0 := (Real.lt_or_ge 0 c).resolve_left hc
        refine ⟨by have := Real.neg_le_neg hle; rwa [Real.neg_zero] at this, fun heq => hc0 ?_⟩
        have := congrArg (- ·) heq; rw [Real.neg_zero, Real.neg_neg] at this; exact this.symm
      -- Use ulim_add on (c * f) + ((-c) * f) = 0!
      have hsum : ulim U hU (fun i => c * f i) m M hm hM +
          ulim U hU (fun i => (-c) * f i) (-M) (-m)
            (fun i => by have := Real.neg_le_neg (hM i); rwa [← Real.neg_mul] at this)
            (fun i => by have := Real.neg_le_neg (hm i); rwa [← Real.neg_mul] at this) = 0 := by
        rw [← ulim_add (m := 0) (M := 0)
          (hm := fun i => by rw [← Real.right_distrib, Real.add_right_neg, Real.zero_mul]; exact Real.le_refl 0)
          (hM := fun i => by rw [← Real.right_distrib, Real.add_right_neg, Real.zero_mul]; exact Real.le_refl 0)]
        exact Real.le_antisymm
          (ulim_le_of_mem (U.upward (fun i _ => by
            rw [← Real.right_distrib, Real.add_right_neg, Real.zero_mul]; exact Real.le_refl 0) U.univ_mem))
          (ulim_ge_of_mem (U.upward (fun i _ => by
            rw [← Real.right_distrib, Real.add_right_neg, Real.zero_mul]; exact Real.le_refl 0) U.univ_mem))
      -- And by positive case, ulim ((-c) * f) = (-c) * Lf!
      have hpos : ulim U hU (fun i => (-c) * f i) (-M) (-m)
          (fun i => by have := Real.neg_le_neg (hM i); rwa [← Real.neg_mul] at this)
          (fun i => by have := Real.neg_le_neg (hm i); rwa [← Real.neg_mul] at this) = (-c) * Lf := by
        apply Real.le_antisymm
        · apply Real.le_of_forall_pos_le_add; intro eps heps
          have hdelta : 0 < eps * Real.inv (-c) := Real.mul_pos heps (Real.inv_pos hnc)
          have hf := ulim_mem_lt (f := f) (hm := hmf) (hM := hMf) (r := Lf + eps * Real.inv (-c)) (by
            have := Real.add_lt_add_left hdelta Lf; rwa [Real.add_zero] at this)
          apply ulim_le_of_mem
          exact U.upward (fun i hi => by
            have := Real.mul_le_mul_of_nonneg_left hi hnc.1
            rw [Real.left_distrib, Real.mul_comm (-c) (eps * Real.inv (-c)), Real.mul_assoc,
                Real.mul_comm (Real.inv (-c)) (-c), Real.mul_inv_cancel (Ne.symm hnc.2), Real.mul_one] at this
            exact this) hf
        · apply Real.le_of_forall_pos_le_add; intro eps heps
          have hdelta : 0 < eps * Real.inv (-c) := Real.mul_pos heps (Real.inv_pos hnc)
          have hf := ulim_mem_gt (f := f) (hm := hmf) (hM := hMf) (r := Lf - eps * Real.inv (-c)) (by
            have := Real.add_lt_add_left (Real.neg_lt_neg hdelta) Lf
            rwa [Real.neg_zero, Real.add_zero] at this)
          have hge : (-c) * Lf - eps ≤ ulim U hU (fun i => (-c) * f i) (-M) (-m)
              (fun i => by have := Real.neg_le_neg (hM i); rwa [← Real.neg_mul] at this)
              (fun i => by have := Real.neg_le_neg (hm i); rwa [← Real.neg_mul] at this) := by
            apply ulim_ge_of_mem
            exact U.upward (fun i hi => by
              have := Real.mul_le_mul_of_nonneg_left hi hnc.1
              rw [Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg,
                  Real.mul_comm (-c) (eps * Real.inv (-c)), Real.mul_assoc,
                  Real.mul_comm (Real.inv (-c)) (-c), Real.mul_inv_cancel (Ne.symm hnc.2), Real.mul_one] at this
              exact this) hf
          have := Real.add_le_add_right hge eps
          rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
      rw [hpos, Real.neg_mul] at hsum
      have := congrArg (· + c * Lf) hsum
      rwa [Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this

end UltrafilterLin

-- ============================================================================
-- SECTION 5: REAL VECTOR SPACES AND HAHN-BANACH THEOREM
-- ============================================================================

section HahnBanach

universe u

structure RealVecSpace where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Real → carrier → carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

namespace RealVecSpace

variable (V : RealVecSpace.{u})

def sub (x y : V.carrier) : V.carrier := V.add x (V.neg y)

theorem add_zero (x : V.carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem add_right_neg (x : V.carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

theorem zero_smul (x : V.carrier) : V.smul 0 x = V.zero := by
  have h : V.add (V.smul 0 x) (V.smul 0 x) = V.smul 0 x := by
    rw [← V.add_smul, Real.add_zero]
  have h2 := congrArg (V.add (V.neg (V.smul 0 x))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

theorem smul_zero (a : Real) : V.smul a V.zero = V.zero := by
  have h : V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero := by
    rw [← V.smul_add, V.zero_add]
  have h2 := congrArg (V.add (V.neg (V.smul a V.zero))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

theorem neg_smul (a : Real) (x : V.carrier) : V.smul (-a) x = V.neg (V.smul a x) := by
  have h : V.add (V.smul a x) (V.smul (-a) x) = V.zero := by
    rw [← V.add_smul, Real.add_right_neg, V.zero_smul]
  have h2 := congrArg (V.add (V.neg (V.smul a x))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h2
  exact h2

theorem smul_neg (a : Real) (x : V.carrier) : V.smul a (V.neg x) = V.neg (V.smul a x) := by
  have h : V.add (V.smul a x) (V.smul a (V.neg x)) = V.zero := by
    rw [← V.smul_add, V.add_right_neg, V.smul_zero]
  have h2 := congrArg (V.add (V.neg (V.smul a x))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add, V.add_zero] at h2
  exact h2

theorem neg_eq_neg_one_smul (x : V.carrier) : V.neg x = V.smul (-1) x := by
  rw [V.neg_smul, V.one_smul]

end RealVecSpace

structure Sublinear (V : RealVecSpace.{u}) where
  toFun : V.carrier → Real
  add_le : ∀ x y, toFun (V.add x y) ≤ toFun x + toFun y
  pos_smul : ∀ (a : Real) (x : V.carrier), 0 ≤ a → toFun (V.smul a x) = a * toFun x

structure Subspace (V : RealVecSpace.{u}) where
  mem : V.carrier → Prop
  zero_mem : mem V.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (V.add x y)
  smul_mem : ∀ (a : Real) {x}, mem x → mem (V.smul a x)

structure PartialLinExt (V : RealVecSpace.{u}) (p : Sublinear V) where
  dom : Subspace V
  val : V.carrier → Real
  map_add : ∀ {x y}, dom.mem x → dom.mem y → val (V.add x y) = val x + val y
  map_smul : ∀ (a : Real) {x}, dom.mem x → val (V.smul a x) = a * val x
  le_p : ∀ {x}, dom.mem x → val x ≤ p.toFun x

-- One-step Hahn-Banach extension
theorem hahn_banach_step {V : RealVecSpace.{u}} {p : Sublinear V}
    (E : PartialLinExt V p) (v0 : V.carrier) (hv0 : ¬E.dom.mem v0) :
    ∃ E' : PartialLinExt V p,
      (∀ x, E.dom.mem x → E'.dom.mem x ∧ E'.val x = E.val x) ∧ E'.dom.mem v0 := by
  -- For all w1, w2 ∈ dom: E.val w1 - p(w1 - v0) ≤ p(w2 + v0) - E.val w2
  have hsep : ∀ w1 w2, E.dom.mem w1 → E.dom.mem w2 →
      E.val w1 - p.toFun (V.add w1 (V.neg v0)) ≤ p.toFun (V.add w2 v0) - E.val w2 := by
    intro w1 w2 hw1 hw2
    have h1 : E.val w1 + E.val w2 ≤ p.toFun (V.add w1 (V.neg v0)) + p.toFun (V.add w2 v0) := by
      have hadd : V.add (V.add w1 (V.neg v0)) (V.add w2 v0) = V.add w1 w2 := by
        calc V.add (V.add w1 (V.neg v0)) (V.add w2 v0)
            = V.add (V.add w1 w2) (V.add (V.neg v0) v0) := by
              rw [V.add_assoc, ← V.add_assoc (V.neg v0), V.add_comm (V.neg v0) w2,
                  V.add_assoc w2, ← V.add_assoc]
          _ = V.add w1 w2 := by rw [V.add_left_neg, V.add_zero]
      calc E.val w1 + E.val w2
          = E.val (V.add w1 w2) := (E.map_add hw1 hw2).symm
        _ ≤ p.toFun (V.add w1 w2) := E.le_p (E.dom.add_mem hw1 hw2)
        _ = p.toFun (V.add (V.add w1 (V.neg v0)) (V.add w2 v0)) := by rw [hadd]
        _ ≤ p.toFun (V.add w1 (V.neg v0)) + p.toFun (V.add w2 v0) := p.add_le _ _
    have h2 := Real.add_le_add_right (Real.add_le_add_right h1 (-E.val w2)) (-p.toFun (V.add w1 (V.neg v0)))
    have hl : E.val w1 + E.val w2 + -E.val w2 + -p.toFun (V.add w1 (V.neg v0)) =
        E.val w1 - p.toFun (V.add w1 (V.neg v0)) := by
      rw [Real.add_assoc (E.val w1), Real.add_right_neg, Real.add_zero]; rfl
    have hr : p.toFun (V.add w1 (V.neg v0)) + p.toFun (V.add w2 v0) + -E.val w2 +
        -p.toFun (V.add w1 (V.neg v0)) = p.toFun (V.add w2 v0) - E.val w2 := by
      rw [Real.add_comm (p.toFun (V.add w1 (V.neg v0))),
          Real.add_assoc (p.toFun (V.add w2 v0)), Real.add_comm (p.toFun (V.add w1 (V.neg v0))),
          ← Real.add_assoc (p.toFun (V.add w2 v0)), Real.add_assoc _ (p.toFun (V.add w1 (V.neg v0))),
          Real.add_right_neg, Real.add_zero]; rfl
    rw [hl, hr] at h2; exact h2
  -- Pick c = sSup {E.val w - p(w - v0) | w ∈ dom}
  let c : Real := Real.sSup
    (fun r => ∃ w, E.dom.mem w ∧ r = E.val w - p.toFun (V.add w (V.neg v0)))
    ⟨E.val V.zero - p.toFun (V.add V.zero (V.neg v0)), V.zero, E.dom.zero_mem, rfl⟩
    ⟨p.toFun (V.add V.zero v0) - E.val V.zero, fun _ ⟨w, hw, hr⟩ =>
      hr ▸ hsep w V.zero hw E.dom.zero_mem⟩
  have hc_low : ∀ w, E.dom.mem w → E.val w - p.toFun (V.add w (V.neg v0)) ≤ c :=
    fun w hw => Real.le_sSup ⟨w, hw, rfl⟩
  have hc_high : ∀ w, E.dom.mem w → c ≤ p.toFun (V.add w v0) - E.val w :=
    fun w hw => Real.sSup_le fun _ ⟨w1, hw1, hr⟩ => hr ▸ hsep w1 w hw1 hw
  -- Unique decomposition in dom + R * v0
  let dom' : Subspace V := {
    mem x := ∃ w a, E.dom.mem w ∧ x = V.add w (V.smul a v0)
    zero_mem := ⟨V.zero, 0, E.dom.zero_mem, by rw [V.zero_smul, V.zero_add]⟩
    add_mem := fun ⟨w1, a1, hw1, h1⟩ ⟨w2, a2, hw2, h2⟩ =>
      ⟨V.add w1 w2, a1 + a2, E.dom.add_mem hw1 hw2, by
        rw [h1, h2, V.add_smul]
        rw [V.add_assoc, ← V.add_assoc (V.smul a1 v0), V.add_comm (V.smul a1 v0) w2,
            V.add_assoc w2, ← V.add_assoc]⟩
    smul_mem := fun b _ ⟨w, a, hw, h⟩ =>
      ⟨V.smul b w, b * a, E.dom.smul_mem b hw, by rw [h, V.smul_add, V.mul_smul]⟩
  }
  have huniq : ∀ w1 w2 a1 a2, E.dom.mem w1 → E.dom.mem w2 →
      V.add w1 (V.smul a1 v0) = V.add w2 (V.smul a2 v0) → w1 = w2 ∧ a1 = a2 := by
    intro w1 w2 a1 a2 hw1 hw2 heq
    have ha : a1 = a2 := Classical.byContradiction fun hne => by
      have hdiff : a1 - a2 ≠ 0 := fun h0 => hne (by
        have := congrArg (· + a2) h0
        rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this)
      have h1 : V.smul (a1 - a2) v0 = V.add w2 (V.neg w1) := by
        rw [Real.sub_eq_add_neg, V.add_smul, V.neg_smul]
        have hstep := congrArg (fun z => V.add (V.add (V.neg w1) z) (V.neg (V.smul a2 v0))) heq
        have hl : V.add (V.add (V.neg w1) (V.add w1 (V.smul a1 v0))) (V.neg (V.smul a2 v0)) =
            V.add (V.smul a1 v0) (V.neg (V.smul a2 v0)) := by
          rw [← V.add_assoc (V.neg w1), V.add_left_neg, V.zero_add]
        have hr : V.add (V.add (V.neg w1) (V.add w2 (V.smul a2 v0))) (V.neg (V.smul a2 v0)) =
            V.add w2 (V.neg w1) := by
          rw [V.add_assoc (V.neg w1), V.add_assoc, V.add_right_neg, V.add_zero, V.add_comm]
        rw [hl, hr] at hstep; exact hstep
      have hv0_mem : E.dom.mem v0 := by
        have h2 : v0 = V.smul (Real.inv (a1 - a2)) (V.add w2 (V.neg w1)) := by
          rw [← h1, ← V.mul_smul, Real.mul_comm, Real.mul_inv_cancel hdiff, V.one_smul]
        rw [h2]
        exact E.dom.smul_mem _ (E.dom.add_mem hw2 (by rw [V.neg_eq_neg_one_smul]; exact E.dom.smul_mem _ hw1))
      exact hv0 hv0_mem
    refine ⟨?_, ha⟩
    subst ha
    have h2 := congrArg (V.add · (V.neg (V.smul a1 v0))) heq
    rwa [V.add_assoc, V.add_right_neg, V.add_zero, V.add_assoc, V.add_right_neg, V.add_zero] at h2
  -- Define val' on dom'
  let val' : V.carrier → Real := fun x =>
    if hx : dom'.mem x then
      let w := Classical.choose hx
      let hwa := Classical.choose_spec hx
      let a := Classical.choose hwa
      E.val w + a * c
    else 0
  have hval'_eq : ∀ w a, E.dom.mem w → val' (V.add w (V.smul a v0)) = E.val w + a * c := by
    intro w a hw
    have hmem : dom'.mem (V.add w (V.smul a v0)) := ⟨w, a, hw, rfl⟩
    change (if hx : dom'.mem (V.add w (V.smul a v0)) then _ else 0) = E.val w + a * c
    rw [dite_eq_left hmem]
    have hspec := Classical.choose_spec (Classical.choose_spec hmem)
    rcases huniq _ w _ a hspec.1 hw hspec.2.symm with ⟨hw', ha'⟩
    dsimp only
    rw [ha', hw']
  refine ⟨{
    dom := dom'
    val := val'
    map_add := fun {x y} hx hy => by
      rcases hx with ⟨w1, a1, hw1, rfl⟩
      rcases hy with ⟨w2, a2, hw2, rfl⟩
      have heq : V.add (V.add w1 (V.smul a1 v0)) (V.add w2 (V.smul a2 v0)) =
          V.add (V.add w1 w2) (V.smul (a1 + a2) v0) := by
        rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul a1 v0), V.add_comm (V.smul a1 v0) w2,
            V.add_assoc w2, ← V.add_assoc]
      rw [heq, hval'_eq _ _ (E.dom.add_mem hw1 hw2), hval'_eq _ _ hw1, hval'_eq _ _ hw2,
          E.map_add hw1 hw2, Real.right_distrib]
      rw [Real.add_assoc, ← Real.add_assoc (E.val w2), Real.add_comm (E.val w2) (a1 * c),
          Real.add_assoc (a1 * c), ← Real.add_assoc]
    map_smul := fun b {x} hx => by
      rcases hx with ⟨w, a, hw, rfl⟩
      rw [V.smul_add, ← V.mul_smul, hval'_eq _ _ (E.dom.smul_mem b hw), hval'_eq _ _ hw,
          E.map_smul b hw, Real.left_distrib, Real.mul_assoc]
    le_p := fun {x} hx => by
      rcases hx with ⟨w, a, hw, rfl⟩
      rw [hval'_eq _ _ hw]
      by_cases ha : 0 < a
      · have hinv : 0 < Real.inv a := Real.inv_pos ha
        have hw' : E.dom.mem (V.smul (Real.inv a) w) := E.dom.smul_mem _ hw
        have hc1 := hc_high (V.smul (Real.inv a) w) hw'
        have hstep := Real.add_le_add_right hc1 (E.val (V.smul (Real.inv a) w))
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at hstep
        have hmul := Real.mul_le_mul_of_nonneg_left hstep ha.1
        rw [Real.left_distrib, E.map_smul _ hw, ← Real.mul_assoc,
            Real.mul_inv_cancel (Ne.symm ha.2), Real.one_mul, Real.add_comm (a * c),
            ← p.pos_smul a _ ha.1, V.smul_add, ← V.mul_smul,
            Real.mul_inv_cancel (Ne.symm ha.2), V.one_smul] at hmul
        exact hmul
      · by_cases ha0 : a = 0
        · subst ha0
          rw [Real.zero_mul, Real.add_zero, V.zero_smul, V.add_zero]
          exact E.le_p hw
        · have hna : 0 < -a := by
            have hle : a ≤ 0 := (Real.lt_or_ge 0 a).resolve_left ha
            refine ⟨by have := Real.neg_le_neg hle; rwa [Real.neg_zero] at this, fun heq => ha0 ?_⟩
            have := congrArg (- ·) heq; rw [Real.neg_zero, Real.neg_neg] at this; exact this.symm
          have hw' : E.dom.mem (V.smul (Real.inv (-a)) w) := E.dom.smul_mem _ hw
          have hc1 := hc_low (V.smul (Real.inv (-a)) w) hw'
          have hstep : E.val (V.smul (Real.inv (-a)) w) - c ≤
              p.toFun (V.add (V.smul (Real.inv (-a)) w) (V.neg v0)) := by
            have h1 := Real.add_le_add_right (Real.add_le_add_right hc1 (p.toFun (V.add (V.smul (Real.inv (-a)) w) (V.neg v0)))) (-c)
            rw [Real.sub_eq_add_neg, Real.add_assoc _ (-p.toFun _), Real.add_left_neg, Real.add_zero] at h1
            have hr : c + p.toFun (V.add (V.smul (Real.inv (-a)) w) (V.neg v0)) + -c =
                p.toFun (V.add (V.smul (Real.inv (-a)) w) (V.neg v0)) := by
              rw [Real.add_comm c, Real.add_assoc, Real.add_right_neg, Real.add_zero]
            rw [hr] at h1; exact h1
          have hmul := Real.mul_le_mul_of_nonneg_left hstep hna.1
          rw [Real.sub_eq_add_neg, Real.left_distrib, E.map_smul _ hw, ← Real.mul_assoc,
              Real.mul_inv_cancel (Ne.symm hna.2), Real.one_mul, Real.mul_neg, Real.neg_mul,
              Real.neg_neg, ← p.pos_smul (-a) _ hna.1, V.smul_add, ← V.mul_smul,
              Real.mul_inv_cancel (Ne.symm hna.2), V.one_smul, V.smul_neg, ← V.neg_smul,
              Real.neg_neg] at hmul
          exact hmul
  }, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨x, 0, hx, by rw [V.zero_smul, V.add_zero]⟩, ?_⟩
    have := hval'_eq x 0 hx
    rwa [V.zero_smul, V.add_zero, Real.zero_mul, Real.add_zero] at this
  · exact ⟨V.zero, 1, E.dom.zero_mem, by rw [V.one_smul, V.zero_add]⟩

-- Full Hahn-Banach theorem via Zorn's Lemma
theorem hahn_banach {V : RealVecSpace.{u}} (p : Sublinear V)
    (W : Subspace V) (f0 : V.carrier → Real)
    (hf_add : ∀ {x y}, W.mem x → W.mem y → f0 (V.add x y) = f0 x + f0 y)
    (hf_smul : ∀ (a : Real) {x}, W.mem x → f0 (V.smul a x) = a * f0 x)
    (hf_le : ∀ {x}, W.mem x → f0 x ≤ p.toFun x) :
    ∃ f : V.carrier → Real,
      (∀ x y, f (V.add x y) = f x + f y) ∧
      (∀ a x, f (V.smul a x) = a * f x) ∧
      (∀ x, f x ≤ p.toFun x) ∧
      (∀ x, W.mem x → f x = f0 x) := by
  let E0 : PartialLinExt V p := ⟨W, f0, hf_add, hf_smul, hf_le⟩
  let S := {E : PartialLinExt V p // ∀ x, W.mem x → E.dom.mem x ∧ E.val x = f0 x}
  let r : S → S → Prop := fun A B => ∀ x, A.1.dom.mem x → B.1.dom.mem x ∧ B.1.val x = A.1.val x
  have hrefl : ∀ A, r A A := fun _ _ h => ⟨h, rfl⟩
  have htrans : ∀ A B C, r A B → r B C → r A C := fun _ _ _ h1 h2 x hx =>
    ⟨(h2 x (h1 x hx).1).1, (h2 x (h1 x hx).1).2.trans (h1 x hx).2⟩
  have hchain : ∀ C : S → Prop, IsChain r C → ∃ U, IsUpperBound r C U := by
    intro C hC
    by_cases hne : ∃ A, C A
    · let domU : Subspace V := {
        mem x := ∃ A, C A ∧ A.1.dom.mem x
        zero_mem := let ⟨A, hA⟩ := hne; ⟨A, hA, A.1.dom.zero_mem⟩
        add_mem := fun ⟨A1, hC1, h1⟩ ⟨A2, hC2, h2⟩ => by
          rcases hC A1 A2 hC1 hC2 with h12 | h21
          · exact ⟨A2, hC2, A2.1.dom.add_mem (h12 _ h1).1 h2⟩
          · exact ⟨A1, hC1, A1.1.dom.add_mem h1 (h21 _ h2).1⟩
        smul_mem := fun a _ ⟨A, hCA, hx⟩ => ⟨A, hCA, A.1.dom.smul_mem a hx⟩
      }
      let valU : V.carrier → Real := fun x =>
        if hx : domU.mem x then (Classical.choose hx).1.val x else 0
      have hvalU_eq : ∀ A, C A → ∀ x, A.1.dom.mem x → valU x = A.1.val x := by
        intro A hCA x hx
        have hmem : domU.mem x := ⟨A, hCA, hx⟩
        change (if hx' : domU.mem x then _ else 0) = A.1.val x
        rw [dite_eq_left hmem]
        have hspec := Classical.choose_spec hmem
        rcases hC A (Classical.choose hmem) hCA hspec.1 with h12 | h21
        · exact (h12 x hx).2
        · exact ((h21 x hspec.2).2).symm
      let EU : PartialLinExt V p := {
        dom := domU
        val := valU
        map_add := fun {x y} ⟨A1, hC1, h1⟩ ⟨A2, hC2, h2⟩ => by
          rcases hC A1 A2 hC1 hC2 with h12 | h21
          · rw [hvalU_eq A2 hC2 _ (A2.1.dom.add_mem (h12 _ h1).1 h2),
                hvalU_eq A2 hC2 _ (h12 _ h1).1, hvalU_eq A2 hC2 _ h2]
            exact A2.1.map_add (h12 _ h1).1 h2
          · rw [hvalU_eq A1 hC1 _ (A1.1.dom.add_mem h1 (h21 _ h2).1),
                hvalU_eq A1 hC1 _ h1, hvalU_eq A1 hC1 _ (h21 _ h2).1]
            exact A1.1.map_add h1 (h21 _ h2).1
        map_smul := fun a {x} ⟨A, hCA, hx⟩ => by
          rw [hvalU_eq A hCA _ (A.1.dom.smul_mem a hx), hvalU_eq A hCA _ hx]
          exact A.1.map_smul a hx
        le_p := fun {x} ⟨A, hCA, hx⟩ => by
          rw [hvalU_eq A hCA _ hx]; exact A.1.le_p hx
      }
      refine ⟨⟨EU, fun x hxW => let ⟨A, hCA⟩ := hne;
        ⟨⟨A, hCA, (A.2 x hxW).1⟩, (hvalU_eq A hCA x (A.2 x hxW).1).trans (A.2 x hxW).2⟩⟩, ?_⟩
      intro A hCA x hx
      exact ⟨⟨A, hCA, hx⟩, hvalU_eq A hCA x hx⟩
    · refine ⟨⟨E0, fun x hx => ⟨hx, rfl⟩⟩, fun A hCA => ?_⟩
      exfalso; exact hne ⟨A, hCA⟩
  rcases zorn_preorder r hrefl htrans hchain with ⟨M, hMmax⟩
  have hfull : ∀ x : V.carrier, M.1.dom.mem x := fun x =>
    Classical.byContradiction fun hnx => by
      rcases hahn_banach_step M.1 x hnx with ⟨E', hME', hxE'⟩
      let M' : S := ⟨E', fun w hw =>
        ⟨(hME' w (M.2 w hw).1).1, (hME' w (M.2 w hw).1).2.trans (M.2 w hw).2⟩⟩
      have hMM' : r M M' := hME'
      have hM'M := hMmax M' hMM'
      exact hnx (hM'M x hxE').1
  exact ⟨M.1.val,
    fun x y => M.1.map_add (hfull x) (hfull y),
    fun a x => M.1.map_smul a (hfull x),
    fun x => M.1.le_p (hfull x),
    fun x hx => (M.2 x hx).2⟩

end HahnBanach

-- ============================================================================
-- SECTION 6: REAL BANACH LATTICES AND KUSRAEV'S DEFINITIONS 4.1 & 4.5
-- ============================================================================

section BanachLattices

universe u v

structure BanachLattice extends RealVecSpace.{u} where
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  add_le_add_right : ∀ {x y}, le x y → ∀ z, le (add x z) (add y z)
  smul_nonneg : ∀ {a : Real} {x : carrier}, 0 ≤ a → le zero x → le zero (smul a x)
  sup : carrier → carrier → carrier
  le_sup_left : ∀ x y, le x (sup x y)
  le_sup_right : ∀ x y, le y (sup x y)
  sup_le : ∀ {x y z}, le x z → le y z → le (sup x y) z
  norm : carrier → Real
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ {x}, norm x = 0 → x = zero
  norm_smul : ∀ (a : Real) (x : carrier), norm (smul a x) = Real.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_mono_abs : ∀ {x y}, le (sup x (neg x)) (sup y (neg y)) → norm x ≤ norm y
  complete : ∀ (s : Nat → carrier),
    (∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) ≤ eps) →
    ∃ x : carrier, ∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n → norm (add (s n) (neg x)) ≤ eps

namespace BanachLattice

variable (X : BanachLattice.{u})

def inf (x y : X.carrier) : X.carrier := X.neg (X.sup (X.neg x) (X.neg y))
def posPart (x : X.carrier) : X.carrier := X.sup x X.zero
def negPart (x : X.carrier) : X.carrier := X.sup (X.neg x) X.zero
def abs (x : X.carrier) : X.carrier := X.sup x (X.neg x)

theorem neg_neg (x : X.carrier) : X.neg (X.neg x) = x := by
  have h := congrArg (X.add · x) (X.add_left_neg (X.neg x))
  rw [X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero, X.zero_add] at h
  exact h

theorem neg_zero : X.neg X.zero = X.zero := by
  have h := X.add_left_neg X.zero
  rwa [X.toRealVecSpace.add_zero] at h

theorem neg_add (x y : X.carrier) : X.neg (X.add x y) = X.add (X.neg x) (X.neg y) := by
  have h : X.add (X.add x y) (X.add (X.neg x) (X.neg y)) = X.zero := by
    calc X.add (X.add x y) (X.add (X.neg x) (X.neg y))
        = X.add (X.add x (X.neg x)) (X.add y (X.neg y)) := by
          rw [X.add_assoc, ← X.add_assoc y (X.neg x), X.add_comm y (X.neg x),
              X.add_assoc (X.neg x), ← X.add_assoc]
      _ = X.zero := by rw [X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_right_neg, X.zero_add]
  have h2 := congrArg (X.add (X.neg (X.add x y))) h
  rw [← X.add_assoc, X.add_left_neg, X.zero_add, X.toRealVecSpace.add_zero] at h2
  exact h2.symm

theorem add_le_add_left {x y : X.carrier} (h : X.le x y) (z : X.carrier) :
    X.le (X.add z x) (X.add z y) := by
  rw [X.add_comm z x, X.add_comm z y]; exact X.add_le_add_right h z

theorem add_le_add {a b c d : X.carrier} (h1 : X.le a b) (h2 : X.le c d) :
    X.le (X.add a c) (X.add b d) :=
  X.le_trans (X.add_le_add_right h1 c) (X.add_le_add_left h2 b)

theorem neg_le_neg {x y : X.carrier} (h : X.le x y) : X.le (X.neg y) (X.neg x) := by
  have h1 := X.add_le_add_left (X.add_le_add_right h (X.neg x)) (X.neg y)
  rwa [X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero,
       ← X.add_assoc, X.add_left_neg, X.zero_add] at h1

theorem inf_le_left (x y : X.carrier) : X.le (X.inf x y) x := by
  have := X.neg_le_neg (X.le_sup_left (X.neg x) (X.neg y))
  rwa [X.neg_neg] at this

theorem inf_le_right (x y : X.carrier) : X.le (X.inf x y) y := by
  have := X.neg_le_neg (X.le_sup_right (X.neg x) (X.neg y))
  rwa [X.neg_neg] at this

theorem le_inf {x y z : X.carrier} (h1 : X.le z x) (h2 : X.le z y) : X.le z (X.inf x y) := by
  have := X.neg_le_neg (X.sup_le (X.neg_le_neg h1) (X.neg_le_neg h2))
  rwa [X.neg_neg] at this

theorem smul_le_smul_of_nonneg {a : Real} {x y : X.carrier} (ha : 0 ≤ a) (h : X.le x y) :
    X.le (X.smul a x) (X.smul a y) := by
  have hdiff : X.le X.zero (X.add y (X.neg x)) := by
    have := X.add_le_add_right h (X.neg x)
    rwa [X.toRealVecSpace.add_right_neg] at this
  have h1 := X.smul_nonneg ha hdiff
  rw [X.smul_add, X.toRealVecSpace.smul_neg] at h1
  have h2 := X.add_le_add_right h1 (X.smul a x)
  rwa [X.zero_add, X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero] at h2

theorem sup_add_right (x y z : X.carrier) :
    X.sup (X.add x z) (X.add y z) = X.add (X.sup x y) z := by
  apply X.le_antisymm
  · exact X.sup_le (X.add_le_add_right (X.le_sup_left x y) z)
                   (X.add_le_add_right (X.le_sup_right x y) z)
  · have h1 : X.le (X.sup x y) (X.add (X.sup (X.add x z) (X.add y z)) (X.neg z)) := by
      apply X.sup_le
      · have := X.add_le_add_right (X.le_sup_left (X.add x z) (X.add y z)) (X.neg z)
        rwa [X.add_assoc, X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero] at this
      · have := X.add_le_add_right (X.le_sup_right (X.add x z) (X.add y z)) (X.neg z)
        rwa [X.add_assoc, X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero] at this
    have := X.add_le_add_right h1 z
    rwa [X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero] at this

theorem inf_add_right (x y z : X.carrier) :
    X.inf (X.add x z) (X.add y z) = X.add (X.inf x y) z := by
  unfold inf
  rw [X.neg_add, X.neg_add, X.sup_add_right, X.neg_add, X.neg_neg]

theorem sup_add_inf (x y : X.carrier) :
    X.add (X.sup x y) (X.inf x y) = X.add x y := by
  have h1 : X.add (X.sup x y) (X.neg (X.add x y)) = X.sup (X.neg y) (X.neg x) := by
    rw [← X.sup_add_right, X.neg_add]
    have hl : X.add x (X.add (X.neg x) (X.neg y)) = X.neg y := by
      rw [← X.add_assoc, X.toRealVecSpace.add_right_neg, X.zero_add]
    have hr : X.add y (X.add (X.neg x) (X.neg y)) = X.neg x := by
      rw [X.add_comm (X.neg x) (X.neg y), ← X.add_assoc, X.toRealVecSpace.add_right_neg, X.zero_add]
    rw [hl, hr]
  have hcomm : X.sup (X.neg y) (X.neg x) = X.sup (X.neg x) (X.neg y) :=
    X.le_antisymm (X.sup_le (X.le_sup_right _ _) (X.le_sup_left _ _))
                  (X.sup_le (X.le_sup_right _ _) (X.le_sup_left _ _))
  rw [hcomm] at h1
  have h2 := congrArg (fun w => X.add (X.add w (X.add x y)) (X.inf x y)) h1
  have hl : X.add (X.add (X.add (X.sup x y) (X.neg (X.add x y))) (X.add x y)) (X.inf x y) =
      X.add (X.sup x y) (X.inf x y) := by
    rw [X.add_assoc (X.sup x y), X.add_left_neg, X.toRealVecSpace.add_zero]
  have hr : X.add (X.add (X.sup (X.neg x) (X.neg y)) (X.add x y)) (X.inf x y) = X.add x y := by
    unfold inf
    rw [X.add_comm (X.sup (X.neg x) (X.neg y)) (X.add x y), X.add_assoc (X.add x y),
        X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero]
  rw [hl, hr] at h2; exact h2

theorem posPart_sub_negPart (x : X.carrier) :
    X.add (X.posPart x) (X.neg (X.negPart x)) = x := by
  have h := X.sup_add_inf x X.zero
  rw [X.toRealVecSpace.add_zero] at h
  have hinf : X.inf x X.zero = X.neg (X.negPart x) := by
    unfold inf negPart; rw [X.neg_zero]
  rwa [hinf] at h

theorem posPart_add_negPart (x : X.carrier) :
    X.add (X.posPart x) (X.negPart x) = X.abs x := by
  have h0_le_abs : X.le X.zero (X.abs x) := by
    have h0 : X.le X.zero (X.add (X.abs x) (X.abs x)) := by
      have := X.add_le_add (X.le_sup_left x (X.neg x)) (X.le_sup_right x (X.neg x))
      rwa [X.toRealVecSpace.add_right_neg] at this
    have hhalf := X.smul_le_smul_of_nonneg (Real.inv_pos (Real.ofNat_pos (n := 2) (by omega))).1 h0
    rw [X.toRealVecSpace.smul_zero, X.smul_add, ← X.add_smul] at hhalf
    have h1 : (Real.ofNat 2).inv + (Real.ofNat 2).inv = 1 := by
      have := Real.half_add_half 1
      rwa [Real.one_mul] at this
    rwa [h1, X.one_smul] at hhalf
  apply X.le_antisymm
  · have ha : X.add (X.posPart x) (X.negPart x) =
        X.sup (X.add x (X.negPart x)) (X.add X.zero (X.negPart x)) := (X.sup_add_right _ _ _).symm
    rw [ha, X.zero_add]
    apply X.sup_le
    · rw [X.add_comm]
      unfold negPart
      rw [← X.sup_add_right, X.add_left_neg, X.zero_add]
      exact X.sup_le h0_le_abs (X.le_sup_left x (X.neg x))
    · unfold negPart
      exact X.sup_le (X.le_sup_right x (X.neg x)) h0_le_abs
  · apply X.sup_le
    · have h1 := X.add_le_add (X.le_sup_left x X.zero) (X.le_sup_right (X.neg x) X.zero)
      rwa [X.toRealVecSpace.add_zero] at h1
    · have h1 := X.add_le_add (X.le_sup_right x X.zero) (X.le_sup_left (X.neg x) X.zero)
      rwa [X.zero_add] at h1

theorem abs_nonneg (x : X.carrier) : X.le X.zero (X.abs x) := by
  rw [← X.posPart_add_negPart]
  have := X.add_le_add (X.le_sup_right x X.zero) (X.le_sup_right (X.neg x) X.zero)
  rwa [X.zero_add] at this

theorem abs_of_nonneg {x : X.carrier} (hx : X.le X.zero x) : X.abs x = x := by
  apply X.le_antisymm
  · apply X.sup_le (X.le_refl x)
    have := X.neg_le_neg hx; rw [X.neg_zero] at this
    exact X.le_trans this hx
  · exact X.le_sup_left x (X.neg x)

theorem abs_neg (x : X.carrier) : X.abs (X.neg x) = X.abs x := by
  unfold abs; rw [X.neg_neg]
  exact X.le_antisymm (X.sup_le (X.le_sup_right _ _) (X.le_sup_left _ _))
                      (X.sup_le (X.le_sup_right _ _) (X.le_sup_left _ _))

theorem abs_add_le (x y : X.carrier) : X.le (X.abs (X.add x y)) (X.add (X.abs x) (X.abs y)) := by
  apply X.sup_le
  · exact X.add_le_add (X.le_sup_left _ _) (X.le_sup_left _ _)
  · rw [X.neg_add]; exact X.add_le_add (X.le_sup_right _ _) (X.le_sup_right _ _)

theorem smul_sup {a : Real} (ha : 0 ≤ a) (x y : X.carrier) :
    X.smul a (X.sup x y) = X.sup (X.smul a x) (X.smul a y) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [X.toRealVecSpace.zero_smul]
    exact (X.le_antisymm (X.sup_le (X.le_refl _) (X.le_refl _)) (X.le_sup_left _ _)).symm
  · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
    apply X.le_antisymm
    · have h1 : X.le (X.sup x y) (X.smul (Real.inv a) (X.sup (X.smul a x) (X.smul a y))) := by
        apply X.sup_le
        · have := X.smul_le_smul_of_nonneg (Real.inv_pos hap).1 (X.le_sup_left (X.smul a x) (X.smul a y))
          rwa [← X.mul_smul, Real.mul_comm, Real.mul_inv_cancel ha0, X.one_smul] at this
        · have := X.smul_le_smul_of_nonneg (Real.inv_pos hap).1 (X.le_sup_right (X.smul a x) (X.smul a y))
          rwa [← X.mul_smul, Real.mul_comm, Real.mul_inv_cancel ha0, X.one_smul] at this
      have := X.smul_le_smul_of_nonneg ha h1
      rwa [← X.mul_smul, Real.mul_inv_cancel ha0, X.one_smul] at this
    · exact X.sup_le (X.smul_le_smul_of_nonneg ha (X.le_sup_left x y))
                     (X.smul_le_smul_of_nonneg ha (X.le_sup_right x y))

theorem abs_smul (a : Real) (x : X.carrier) : X.abs (X.smul a x) = X.smul (Real.abs a) (X.abs x) := by
  by_cases ha : 0 ≤ a
  · rw [Real.abs_of_nonneg ha]; unfold abs
    rw [X.smul_sup ha, X.toRealVecSpace.smul_neg]
  · have ha' : a < 0 := (Real.lt_or_ge a 0).resolve_right ha
    have hna : 0 ≤ -a := by have := Real.neg_le_neg ha'.1; rwa [Real.neg_zero] at this
    rw [Real.abs_of_neg ha', ← X.abs_neg, ← X.toRealVecSpace.neg_smul]
    unfold abs; rw [X.smul_sup hna, X.toRealVecSpace.smul_neg]

theorem norm_zero : X.norm X.zero = 0 := by
  have h := X.norm_smul 0 X.zero
  rw [X.toRealVecSpace.zero_smul, Real.abs_of_nonneg (Real.le_refl 0), Real.zero_mul] at h
  exact h

theorem norm_neg (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [X.toRealVecSpace.neg_eq_neg_one_smul, X.norm_smul, Real.abs_neg,
      Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul]

theorem norm_abs (x : X.carrier) : X.norm (X.abs x) = X.norm x := by
  apply Real.le_antisymm
  · apply X.norm_mono_abs
    change X.le (X.abs (X.abs x)) (X.abs x)
    rw [X.abs_of_nonneg (X.abs_nonneg x)]
    exact X.le_refl _
  · apply X.norm_mono_abs
    change X.le (X.abs x) (X.abs (X.abs x))
    rw [X.abs_of_nonneg (X.abs_nonneg x)]
    exact X.le_refl _

theorem norm_mono_nonneg {x y : X.carrier} (hx : X.le X.zero x) (hxy : X.le x y) :
    X.norm x ≤ X.norm y := by
  apply X.norm_mono_abs
  change X.le (X.abs x) (X.abs y)
  rw [X.abs_of_nonneg hx, X.abs_of_nonneg (X.le_trans hx hxy)]
  exact hxy

-- Riesz decomposition lemma (for 0 ≤ x ≤ y + z with y, z ≥ 0)
theorem riesz_decomp {x y z : X.carrier}
    (hx : X.le X.zero x) (hy : X.le X.zero y) (hz : X.le X.zero z)
    (hle : X.le x (X.add y z)) :
    ∃ x1 x2 : X.carrier, X.le X.zero x1 ∧ X.le x1 y ∧
      X.le X.zero x2 ∧ X.le x2 z ∧ X.add x1 x2 = x := by
  let x1 := X.inf x y
  let x2 := X.add x (X.neg x1)
  refine ⟨x1, x2, X.le_inf hx hy, X.inf_le_right x y, ?_, ?_, ?_⟩
  · have := X.add_le_add_right (X.inf_le_left x y) (X.neg x1)
    rwa [X.toRealVecSpace.add_right_neg] at this
  · -- x - (x ∧ y) ≤ z ⇔ x - z ≤ x ∧ y
    have h1 : X.le (X.add x (X.neg z)) x1 := by
      apply X.le_inf
      · have := X.add_le_add_left (X.neg_le_neg hz) x
        rwa [X.neg_zero, X.toRealVecSpace.add_zero] at this
      · have := X.add_le_add_right hle (X.neg z)
        rwa [X.add_assoc, X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero] at this
    have h2 := X.add_le_add_right (X.add_le_add_right h1 z) (X.neg x1)
    have hl : X.add (X.add (X.add x (X.neg z)) z) (X.neg x1) = x2 := by
      rw [X.add_assoc x (X.neg z) z, X.add_left_neg, X.toRealVecSpace.add_zero]
    have hr : X.add (X.add x1 z) (X.neg x1) = z := by
      rw [X.add_comm x1 z, X.add_assoc z, X.toRealVecSpace.add_right_neg, X.toRealVecSpace.add_zero]
    rw [hl, hr] at h2; exact h2
  · show X.add x1 (X.add x (X.neg x1)) = x
    rw [X.add_comm x1, X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero]

theorem inf_add_le {x y z : X.carrier}
    (hx : X.le X.zero x) (hy : X.le X.zero y) (hz : X.le X.zero z) :
    X.le (X.inf (X.add x y) z) (X.add (X.inf x z) (X.inf y z)) := by
  have hw0 : X.le X.zero (X.inf (X.add x y) z) :=
    X.le_inf (by have := X.add_le_add hx hy; rwa [X.zero_add] at this) hz
  rcases X.riesz_decomp hw0 hx hy (X.inf_le_left _ _) with ⟨w1, w2, hw10, hw1x, hw20, hw2y, hsum⟩
  rw [← hsum]
  have hw1z : X.le w1 z :=
    X.le_trans (by have := X.add_le_add_left hw20 w1; rwa [X.toRealVecSpace.add_zero] at this)
               (hsum.symm ▸ X.inf_le_right _ _)
  have hw2z : X.le w2 z :=
    X.le_trans (by have := X.add_le_add_right hw10 w2; rwa [X.zero_add] at this)
               (hsum.symm ▸ X.inf_le_right _ _)
  exact X.add_le_add (X.le_inf hw1x hw1z) (X.le_inf hw2y hw2z)

end BanachLattice

-- Positive bounded linear operators between Banach lattices
structure PositiveOp (Y : BanachLattice.{v}) (X : BanachLattice.{u}) where
  toFun : Y.carrier → X.carrier
  map_add : ∀ y1 y2, toFun (Y.add y1 y2) = X.add (toFun y1) (toFun y2)
  map_smul : ∀ (a : Real) (y : Y.carrier), toFun (Y.smul a y) = X.smul a (toFun y)
  map_nonneg : ∀ {y}, Y.le Y.zero y → X.le X.zero (toFun y)
  bounded : ∃ C : Real, 0 ≤ C ∧ ∀ y, X.norm (toFun y) ≤ C * Y.norm y

namespace PositiveOp

variable {Y : BanachLattice.{v}} {X : BanachLattice.{u}}

theorem map_zero (T : PositiveOp Y X) : T.toFun Y.zero = X.zero := by
  have h := T.map_smul 0 Y.zero
  rw [Y.toRealVecSpace.zero_smul, X.toRealVecSpace.zero_smul] at h
  exact h

theorem map_neg (T : PositiveOp Y X) (y : Y.carrier) :
    T.toFun (Y.neg y) = X.neg (T.toFun y) := by
  rw [Y.toRealVecSpace.neg_eq_neg_one_smul, T.map_smul, ← X.toRealVecSpace.neg_eq_neg_one_smul]

theorem map_le (T : PositiveOp Y X) {y1 y2 : Y.carrier} (h : Y.le y1 y2) :
    X.le (T.toFun y1) (T.toFun y2) := by
  have hdiff : Y.le Y.zero (Y.add y2 (Y.neg y1)) := by
    have := Y.add_le_add_right h (Y.neg y1)
    rwa [Y.toRealVecSpace.add_right_neg] at this
  have h1 := T.map_nonneg hdiff
  rw [T.map_add, T.map_neg] at h1
  have := X.add_le_add_right h1 (T.toFun y1)
  rwa [X.zero_add, X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero] at this

noncomputable def opNorm (T : PositiveOp Y X) : Real :=
  Real.sInf (fun C : Real => 0 ≤ C ∧ ∀ y, X.norm (T.toFun y) ≤ C * Y.norm y)
    T.bounded
    ⟨0, fun _ h => h.1⟩

theorem opNorm_nonneg (T : PositiveOp Y X) : 0 ≤ T.opNorm :=
  Real.le_sInf fun _ h => h.1

theorem opNorm_le (T : PositiveOp Y X) {C : Real} (hC : 0 ≤ C)
    (h : ∀ y, X.norm (T.toFun y) ≤ C * Y.norm y) : T.opNorm ≤ C :=
  Real.sInf_le ⟨hC, h⟩

theorem norm_map_le (T : PositiveOp Y X) (y : Y.carrier) :
    X.norm (T.toFun y) ≤ T.opNorm * Y.norm y := by
  apply Real.le_of_forall_pos_le_add; intro eps heps
  by_cases hy : Y.norm y = 0
  · have hy0 : y = Y.zero := Y.norm_eq_zero hy
    rw [hy0, T.map_zero, X.norm_zero, Y.norm_zero, Real.mul_zero, Real.zero_add]
    exact heps.1
  · have hyp : 0 < Y.norm y := ⟨Y.norm_nonneg y, Ne.symm hy⟩
    have hdelta : 0 < eps * Real.inv (Y.norm y) := Real.mul_pos heps (Real.inv_pos hyp)
    have hex : ∃ C, (0 ≤ C ∧ ∀ z, X.norm (T.toFun z) ≤ C * Y.norm z) ∧
        C ≤ T.opNorm + eps * Real.inv (Y.norm y) :=
      Classical.byContradiction fun hnone => by
        have hlb : T.opNorm + eps * Real.inv (Y.norm y) ≤ T.opNorm :=
          Real.le_sInf fun C hC =>
            ((Real.lt_or_ge (T.opNorm + eps * Real.inv (Y.norm y)) C).resolve_right
              fun hle => hnone ⟨C, hC, hle⟩).1
        have hlt : T.opNorm < T.opNorm + eps * Real.inv (Y.norm y) := by
          have := Real.add_lt_add_left hdelta T.opNorm; rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hlb hlt
    rcases hex with ⟨C, ⟨_, hC⟩, hCle⟩
    calc X.norm (T.toFun y)
        ≤ C * Y.norm y := hC y
      _ ≤ (T.opNorm + eps * Real.inv (Y.norm y)) * Y.norm y :=
          Real.mul_le_mul_of_nonneg_right hCle hyp.1
      _ = T.opNorm * Y.norm y + eps := by
          rw [Real.right_distrib, Real.mul_assoc, Real.mul_comm (Real.inv (Y.norm y)),
              Real.mul_inv_cancel hy, Real.mul_one]

end PositiveOp

-- Closed sublattice of a Banach lattice
structure ClosedSublattice (Y : BanachLattice.{v}) where
  mem : Y.carrier → Prop
  zero_mem : mem Y.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (Y.add x y)
  smul_mem : ∀ (a : Real) {x}, mem x → mem (Y.smul a x)
  sup_mem : ∀ {x y}, mem x → mem y → mem (Y.sup x y)
  closed : ∀ (s : Nat → Y.carrier) (x : Y.carrier),
    (∀ n, mem (s n)) →
    (∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n → Y.norm (Y.add (s n) (Y.neg x)) ≤ eps) →
    mem x

def ClosedSublattice.toBanachLattice {Y : BanachLattice.{v}} (S : ClosedSublattice Y) :
    BanachLattice.{v} where
  carrier := {y : Y.carrier // S.mem y}
  zero := ⟨Y.zero, S.zero_mem⟩
  add x y := ⟨Y.add x.1 y.1, S.add_mem x.2 y.2⟩
  neg x := ⟨Y.neg x.1, by rw [Y.toRealVecSpace.neg_eq_neg_one_smul]; exact S.smul_mem _ x.2⟩
  smul a x := ⟨Y.smul a x.1, S.smul_mem a x.2⟩
  add_comm x y := Subtype.ext (Y.add_comm x.1 y.1)
  add_assoc x y z := Subtype.ext (Y.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (Y.zero_add x.1)
  add_left_neg x := Subtype.ext (Y.add_left_neg x.1)
  one_smul x := Subtype.ext (Y.one_smul x.1)
  mul_smul a b x := Subtype.ext (Y.mul_smul a b x.1)
  smul_add a x y := Subtype.ext (Y.smul_add a x.1 y.1)
  add_smul a b x := Subtype.ext (Y.add_smul a b x.1)
  le x y := Y.le x.1 y.1
  le_refl x := Y.le_refl x.1
  le_antisymm h1 h2 := Subtype.ext (Y.le_antisymm h1 h2)
  le_trans h1 h2 := Y.le_trans h1 h2
  add_le_add_right h z := Y.add_le_add_right h z.1
  smul_nonneg ha hx := Y.smul_nonneg ha hx
  sup x y := ⟨Y.sup x.1 y.1, S.sup_mem x.2 y.2⟩
  le_sup_left x y := Y.le_sup_left x.1 y.1
  le_sup_right x y := Y.le_sup_right x.1 y.1
  sup_le h1 h2 := Y.sup_le h1 h2
  norm x := Y.norm x.1
  norm_nonneg x := Y.norm_nonneg x.1
  norm_eq_zero h := Subtype.ext (Y.norm_eq_zero h)
  norm_smul a x := Y.norm_smul a x.1
  norm_add_le x y := Y.norm_add_le x.1 y.1
  norm_mono_abs h := Y.norm_mono_abs h
  complete s hs := by
    rcases Y.complete (fun n => (s n).1) hs with ⟨x, hx⟩
    exact ⟨⟨x, S.closed (fun n => (s n).1) x (fun n => (s n).2) hx⟩, hx⟩

-- Lattice isometry between Banach lattices
structure LatticeIsometry (X : BanachLattice.{u}) (E : BanachLattice.{v}) where
  toFun : X.carrier → E.carrier
  map_add : ∀ x y, toFun (X.add x y) = E.add (toFun x) (toFun y)
  map_smul : ∀ (a : Real) (x : X.carrier), toFun (X.smul a x) = E.smul a (toFun x)
  map_sup : ∀ x y, toFun (X.sup x y) = E.sup (toFun x) (toFun y)
  map_norm : ∀ x, E.norm (toFun x) = X.norm x

-- Definition 4.1 (A. G. Kusraev, Mat. Stud. 38(2), 2012, p. 206):
-- A real Banach lattice X is λ-injective if for every Banach lattice Y,
-- closed sublattice Y0 ⊂ Y, and positive operator T0 : Y0 → X, there exists
-- a positive extension T : Y → X with ‖T‖ ≤ λ ‖T0‖.
def IsLambdaInjective (lam : Real) (X : BanachLattice.{u}) : Prop :=
  ∀ (Y : BanachLattice.{v}) (Y0 : ClosedSublattice Y)
    (T0 : PositiveOp Y0.toBanachLattice X),
    ∃ T : PositiveOp Y X,
      (∀ (y : Y.carrier) (hy : Y0.mem y), T.toFun y = T0.toFun ⟨y, hy⟩) ∧
      T.opNorm ≤ lam * T0.opNorm

-- 1-injective Banach lattice
def IsInjective (X : BanachLattice.{u}) : Prop :=
  IsLambdaInjective.{u, v} 1 X

-- Definition 4.5 (A. G. Kusraev, Mat. Stud. 38(2), 2012, pp. 206-207):
-- An injective envelope of a Banach lattice X is a pair (E, ι) with E an
-- injective Banach lattice and ι : X → E a lattice isometry such that the only
-- sublattice of E that is injective and contains ι(X) is E itself.
def IsInjectiveEnvelope (X E : BanachLattice.{u}) (ι : LatticeIsometry X E) : Prop :=
  IsInjective.{u, v} E ∧
  ∀ (F : ClosedSublattice E),
    (∀ x : X.carrier, F.mem (ι.toFun x)) →
    IsInjective.{u, u} F.toBanachLattice →
    ∀ u : E.carrier, F.mem u

end BanachLattices

-- ============================================================================
-- SECTION 7A: POSITIVE NORMING FUNCTIONALS, M_φ, AND FREUDENTHAL APPROXIMATION
-- ============================================================================

section AMSpaceAndFreudenthal

universe u

-- Positive contractive linear functionals on a Banach lattice X (elements of B_{X^*}^+)
structure PosNormFunc (X : BanachLattice.{u}) where
  toFun : X.carrier → Real
  map_add : ∀ x y, toFun (X.add x y) = toFun x + toFun y
  map_smul : ∀ (a : Real) (x : X.carrier), toFun (X.smul a x) = a * toFun x
  map_nonneg : ∀ {x}, X.le X.zero x → 0 ≤ toFun x
  le_norm : ∀ {x}, X.le X.zero x → toFun x ≤ X.norm x

namespace PosNormFunc

variable {X : BanachLattice.{u}}

theorem map_zero (φ : PosNormFunc X) : φ.toFun X.zero = 0 := by
  have h := φ.map_smul 0 X.zero
  rw [X.toRealVecSpace.zero_smul, Real.zero_mul] at h; exact h

theorem map_neg (φ : PosNormFunc X) (x : X.carrier) : φ.toFun (X.neg x) = -(φ.toFun x) := by
  rw [X.toRealVecSpace.neg_eq_neg_one_smul, φ.map_smul, Real.neg_mul, Real.one_mul]

theorem map_le (φ : PosNormFunc X) {x y : X.carrier} (h : X.le x y) : φ.toFun x ≤ φ.toFun y := by
  have hdiff : X.le X.zero (X.add y (X.neg x)) := by
    have := X.add_le_add_right h (X.neg x); rwa [X.toRealVecSpace.add_right_neg] at this
  have h1 := φ.map_nonneg hdiff
  rw [φ.map_add, φ.map_neg] at h1
  have := Real.add_le_add_right h1 (φ.toFun x)
  rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this

theorem abs_map_le (φ : PosNormFunc X) (x : X.carrier) : Real.abs (φ.toFun x) ≤ φ.toFun (X.abs x) := by
  rw [Real.abs_le]
  exact ⟨by have := φ.map_le (X.le_sup_right x (X.neg x))
            rw [φ.map_neg] at this
            have := Real.neg_le_neg this; rwa [Real.neg_neg] at this,
         φ.map_le (X.le_sup_left x (X.neg x))⟩

end PosNormFunc

-- Hahn-Banach norming lemma: for every x ∈ X, ∃ φ ∈ B_{X^*}^+ with φ(|x|) = ‖x‖
theorem exists_posNormFunc_eq_norm {X : BanachLattice.{u}} (x : X.carrier) :
    ∃ φ : PosNormFunc X, φ.toFun (X.abs x) = X.norm x := by
  let p : Sublinear X.toRealVecSpace := {
    toFun y := X.norm (X.posPart y)
    add_le y1 y2 := by
      have hle : X.le (X.posPart (X.add y1 y2)) (X.add (X.posPart y1) (X.posPart y2)) := by
        apply X.sup_le
        · exact X.add_le_add (X.le_sup_left y1 X.zero) (X.le_sup_left y2 X.zero)
        · have := X.add_le_add (X.le_sup_right y1 X.zero) (X.le_sup_right y2 X.zero)
          rwa [X.zero_add] at this
      exact Real.le_trans (X.norm_mono_nonneg (X.le_sup_right _ _) hle) (X.norm_add_le _ _)
    pos_smul a y ha := by
      unfold BanachLattice.posPart
      have hsup := X.smul_sup ha y X.zero
      rw [X.toRealVecSpace.smul_zero] at hsup
      rw [← hsup, X.norm_smul, Real.abs_of_nonneg ha]
  }
  let u := X.abs x
  have hu0 : X.le X.zero u := X.abs_nonneg x
  let W : Subspace X.toRealVecSpace := {
    mem y := ∃ t : Real, y = X.smul t u
    zero_mem := ⟨0, (X.toRealVecSpace.zero_smul u).symm⟩
    add_mem := fun {y1 y2} ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [h1, h2, X.add_smul]⟩
    smul_mem := fun a {y} ⟨t, h⟩ => ⟨a * t, by rw [h, X.mul_smul]⟩
  }
  by_cases hnx : X.norm x = 0
  · refine ⟨{
      toFun _ := 0
      map_add _ _ := (Real.add_zero 0).symm
      map_smul _ _ := (Real.mul_zero _).symm
      map_nonneg _ := Real.le_refl 0
      le_norm {y} _ := X.norm_nonneg y
    }, hnx.symm⟩
  · have hu_ne : u ≠ X.zero := fun h0 => hnx (by
      rw [← X.norm_abs]; change X.norm u = 0; rw [h0, X.norm_zero])
    have huniq : ∀ t1 t2 : Real, X.smul t1 u = X.smul t2 u → t1 = t2 := fun t1 t2 heq =>
      Classical.byContradiction fun hne => by
        have hdiff : t1 - t2 ≠ 0 := fun h0 => hne (by
          have := congrArg (· + t2) h0
          rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this)
        have h1 : X.smul (t1 - t2) u = X.zero := by
          rw [Real.sub_eq_add_neg, X.add_smul, X.toRealVecSpace.neg_smul, heq, X.toRealVecSpace.add_right_neg]
        have h2 := congrArg (X.smul (Real.inv (t1 - t2))) h1
        rw [← X.mul_smul, Real.mul_comm, Real.mul_inv_cancel hdiff, X.one_smul, X.toRealVecSpace.smul_zero] at h2
        exact hu_ne h2
    let f0 : X.carrier → Real := fun y =>
      if hy : W.mem y then Classical.choose hy * X.norm x else 0
    have hf0_eq : ∀ t : Real, f0 (X.smul t u) = t * X.norm x := fun t => by
      have hmem : W.mem (X.smul t u) := ⟨t, rfl⟩
      change (if hy : W.mem (X.smul t u) then _ else 0) = t * X.norm x
      rw [dite_eq_left hmem]
      rw [huniq _ t (Classical.choose_spec hmem).symm]
    rcases hahn_banach p W f0
      (fun {y1 y2} ⟨t1, h1⟩ ⟨t2, h2⟩ => by
        rw [h1, h2, ← X.add_smul, hf0_eq, hf0_eq, hf0_eq, Real.right_distrib])
      (fun a {y} ⟨t, h⟩ => by
        rw [h, ← X.mul_smul, hf0_eq, hf0_eq, Real.mul_assoc])
      (fun {y} ⟨t, h⟩ => by
        rw [h, hf0_eq]
        show t * X.norm x ≤ X.norm (X.posPart (X.smul t u))
        by_cases ht : 0 ≤ t
        · have hpos : X.posPart (X.smul t u) = X.smul t u := by
            apply X.le_antisymm
            · exact X.sup_le (X.le_refl _) (X.smul_nonneg ht hu0)
            · exact X.le_sup_left _ _
          rw [hpos, X.norm_smul, Real.abs_of_nonneg ht, X.norm_abs]
          exact Real.le_refl _
        · have ht' : t < 0 := (Real.lt_or_ge t 0).resolve_right ht
          have hle0 : t * X.norm x ≤ 0 := by
            have hnt : 0 ≤ -t := by have := Real.neg_le_neg ht'.1; rwa [Real.neg_zero] at this
            have := Real.neg_le_neg (Real.mul_nonneg hnt (X.norm_nonneg x))
            rwa [Real.neg_mul, Real.neg_neg, Real.neg_zero] at this
          exact Real.le_trans hle0 (X.norm_nonneg _)) with ⟨f, hf_add, hf_smul, hf_le, hf_ext⟩
    refine ⟨{
      toFun := f
      map_add := hf_add
      map_smul := hf_smul
      map_nonneg := fun {y} hy => by
        have hny : X.le (X.neg y) X.zero := by
          have := X.neg_le_neg hy; rwa [X.neg_zero] at this
        have hpos : X.posPart (X.neg y) = X.zero :=
          X.le_antisymm (X.sup_le hny (X.le_refl _)) (X.le_sup_right _ _)
        have h1 : f (X.neg y) ≤ 0 := by
          have hle := hf_le (X.neg y)
          change f (X.neg y) ≤ X.norm (X.posPart (X.neg y)) at hle
          rwa [hpos, X.norm_zero] at hle
        rw [X.toRealVecSpace.neg_eq_neg_one_smul, hf_smul, Real.neg_mul, Real.one_mul] at h1
        have := Real.neg_le_neg h1; rwa [Real.neg_neg, Real.neg_zero] at this
      le_norm := fun {y} hy => by
        have hpos : X.posPart y = y :=
          X.le_antisymm (X.sup_le (X.le_refl _) hy) (X.le_sup_left _ _)
        have hle := hf_le y
        change f y ≤ X.norm (X.posPart y) at hle
        rwa [hpos] at hle
    }, ?_⟩
    have hmem : W.mem u := ⟨1, (X.one_smul u).symm⟩
    have hfu := hf_ext u hmem
    show f u = X.norm x
    rw [hfu]
    have h2 := hf0_eq 1
    rwa [X.one_smul, Real.one_mul] at h2

-- The Dedekind σ-complete AM-space M_φ with strong order unit e = φ
structure AMSpaceElem (X : BanachLattice.{u}) (φ : PosNormFunc X) where
  toFun : X.carrier → Real
  map_add : ∀ x y, toFun (X.add x y) = toFun x + toFun y
  map_smul : ∀ (a : Real) (x : X.carrier), toFun (X.smul a x) = a * toFun x
  dom_bound : ∃ C : Real, 0 ≤ C ∧ ∀ x, X.le X.zero x → Real.abs (toFun x) ≤ C * φ.toFun x

namespace AMSpaceElem

variable {X : BanachLattice.{u}} {φ : PosNormFunc X}

@[ext]
theorem ext {m1 m2 : AMSpaceElem X φ} (h : ∀ x, m1.toFun x = m2.toFun x) : m1 = m2 := by
  cases m1; cases m2; congr; funext x; exact h x

theorem ext_nonneg {m1 m2 : AMSpaceElem X φ}
    (h : ∀ x, X.le X.zero x → m1.toFun x = m2.toFun x) : m1 = m2 := by
  apply ext; intro x
  have hx := X.posPart_sub_negPart x
  rw [← hx, m1.map_add, m2.map_add,
      X.toRealVecSpace.neg_eq_neg_one_smul, m1.map_smul, m2.map_smul,
      h (X.posPart x) (X.le_sup_right _ _), h (X.negPart x) (X.le_sup_right _ _)]

def zero : AMSpaceElem X φ where
  toFun _ := 0
  map_add _ _ := (Real.add_zero 0).symm
  map_smul _ _ := (Real.mul_zero _).symm
  dom_bound := ⟨0, Real.le_refl 0, fun _ _ => by
    rw [Real.abs_of_nonneg (Real.le_refl 0), Real.zero_mul]; exact Real.le_refl 0⟩

def unit : AMSpaceElem X φ where
  toFun := φ.toFun
  map_add := φ.map_add
  map_smul := φ.map_smul
  dom_bound := ⟨1, Real.zero_lt_one.1, fun x hx => by
    rw [Real.abs_of_nonneg (φ.map_nonneg hx), Real.one_mul]; exact Real.le_refl _⟩

def add (m1 m2 : AMSpaceElem X φ) : AMSpaceElem X φ where
  toFun x := m1.toFun x + m2.toFun x
  map_add x y := by
    rw [m1.map_add, m2.map_add]
    rw [Real.add_assoc, ← Real.add_assoc (m1.toFun y), Real.add_comm (m1.toFun y) (m2.toFun x),
        Real.add_assoc (m2.toFun x), ← Real.add_assoc]
  map_smul a x := by rw [m1.map_smul, m2.map_smul, Real.left_distrib]
  dom_bound := by
    rcases m1.dom_bound with ⟨C1, hC1, h1⟩
    rcases m2.dom_bound with ⟨C2, hC2, h2⟩
    refine ⟨C1 + C2, by simpa [Real.add_zero] using Real.add_le_add hC1 hC2, fun x hx => ?_⟩
    calc Real.abs (m1.toFun x + m2.toFun x)
        ≤ Real.abs (m1.toFun x) + Real.abs (m2.toFun x) := Real.abs_add _ _
      _ ≤ C1 * φ.toFun x + C2 * φ.toFun x := Real.add_le_add (h1 x hx) (h2 x hx)
      _ = (C1 + C2) * φ.toFun x := (Real.right_distrib C1 C2 (φ.toFun x)).symm

def neg (m : AMSpaceElem X φ) : AMSpaceElem X φ where
  toFun x := -(m.toFun x)
  map_add x y := by rw [m.map_add, Real.neg_add]
  map_smul a x := by rw [m.map_smul, Real.mul_neg]
  dom_bound := by
    rcases m.dom_bound with ⟨C, hC, h⟩
    exact ⟨C, hC, fun x hx => by rw [Real.abs_neg]; exact h x hx⟩

noncomputable def smul (a : Real) (m : AMSpaceElem X φ) : AMSpaceElem X φ where
  toFun x := a * m.toFun x
  map_add x y := by rw [m.map_add, Real.left_distrib]
  map_smul b x := by rw [m.map_smul, ← Real.mul_assoc, Real.mul_comm a b, Real.mul_assoc]
  dom_bound := by
    rcases m.dom_bound with ⟨C, hC, h⟩
    refine ⟨Real.abs a * C, Real.mul_nonneg (Real.abs_nonneg a) hC, fun x hx => ?_⟩
    rw [Real.abs_mul, Real.mul_assoc]
    exact Real.mul_le_mul_of_nonneg_left (h x hx) (Real.abs_nonneg a)

def le (m1 m2 : AMSpaceElem X φ) : Prop :=
  ∀ x, X.le X.zero x → m1.toFun x ≤ m2.toFun x

theorem le_refl (m : AMSpaceElem X φ) : le m m := fun _ _ => Real.le_refl _

theorem le_antisymm {m1 m2 : AMSpaceElem X φ} (h1 : le m1 m2) (h2 : le m2 m1) : m1 = m2 :=
  ext_nonneg fun x hx => Real.le_antisymm (h1 x hx) (h2 x hx)

theorem le_trans {m1 m2 m3 : AMSpaceElem X φ} (h1 : le m1 m2) (h2 : le m2 m3) : le m1 m3 :=
  fun x hx => Real.le_trans (h1 x hx) (h2 x hx)

theorem map_zero (m : AMSpaceElem X φ) : m.toFun X.zero = 0 := by
  have h := m.map_smul 0 X.zero; rw [X.toRealVecSpace.zero_smul, Real.zero_mul] at h; exact h

theorem map_neg (m : AMSpaceElem X φ) (x : X.carrier) : m.toFun (X.neg x) = -(m.toFun x) := by
  rw [X.toRealVecSpace.neg_eq_neg_one_smul, m.map_smul, Real.neg_mul, Real.one_mul]

noncomputable def amNorm (m : AMSpaceElem X φ) : Real :=
  Real.sInf (fun C : Real => 0 ≤ C ∧ ∀ x, X.le X.zero x → Real.abs (m.toFun x) ≤ C * φ.toFun x)
    m.dom_bound ⟨0, fun _ h => h.1⟩

theorem amNorm_nonneg (m : AMSpaceElem X φ) : 0 ≤ amNorm m :=
  Real.le_sInf fun _ h => h.1

theorem abs_le_amNorm (m : AMSpaceElem X φ) {x : X.carrier} (hx : X.le X.zero x) :
    Real.abs (m.toFun x) ≤ amNorm m * φ.toFun x := by
  apply Real.le_of_forall_pos_le_add; intro eps heps
  by_cases hfx : φ.toFun x = 0
  · rcases m.dom_bound with ⟨C, _, hC⟩
    have h1 := hC x hx
    rw [hfx, Real.mul_zero] at h1
    rw [hfx, Real.mul_zero, Real.zero_add]
    exact Real.le_trans h1 heps.1
  · have hfp : 0 < φ.toFun x := ⟨φ.map_nonneg hx, Ne.symm hfx⟩
    have hdelta : 0 < eps * Real.inv (φ.toFun x) := Real.mul_pos heps (Real.inv_pos hfp)
    have hex : ∃ C, (0 ≤ C ∧ ∀ z, X.le X.zero z → Real.abs (m.toFun z) ≤ C * φ.toFun z) ∧
        C ≤ amNorm m + eps * Real.inv (φ.toFun x) :=
      Classical.byContradiction fun hnone => by
        have hlb : amNorm m + eps * Real.inv (φ.toFun x) ≤ amNorm m :=
          Real.le_sInf fun C hC =>
            ((Real.lt_or_ge (amNorm m + eps * Real.inv (φ.toFun x)) C).resolve_right
              fun hle => hnone ⟨C, hC, hle⟩).1
        have hlt : amNorm m < amNorm m + eps * Real.inv (φ.toFun x) := by
          have := Real.add_lt_add_left hdelta (amNorm m); rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hlb hlt
    rcases hex with ⟨C, ⟨_, hC⟩, hCle⟩
    calc Real.abs (m.toFun x)
        ≤ C * φ.toFun x := hC x hx
      _ ≤ (amNorm m + eps * Real.inv (φ.toFun x)) * φ.toFun x :=
          Real.mul_le_mul_of_nonneg_right hCle hfp.1
      _ = amNorm m * φ.toFun x + eps := by
          rw [Real.right_distrib, Real.mul_assoc, Real.mul_comm (Real.inv (φ.toFun x)),
              Real.mul_inv_cancel hfx, Real.mul_one]

theorem amNorm_le (m : AMSpaceElem X φ) {C : Real} (hC : 0 ≤ C)
    (h : ∀ x, X.le X.zero x → Real.abs (m.toFun x) ≤ C * φ.toFun x) : amNorm m ≤ C :=
  Real.sInf_le ⟨hC, h⟩

-- Helper: extend an additive positively homogeneous function on X_+ to a linear functional on X
theorem extend_from_cone (g : X.carrier → Real)
    (hg_add : ∀ {x y}, X.le X.zero x → X.le X.zero y → g (X.add x y) = g x + g y)
    (hg_smul : ∀ {a : Real} {x}, 0 ≤ a → X.le X.zero x → g (X.smul a x) = a * g x) :
    (∀ x y, (g (X.posPart (X.add x y)) - g (X.negPart (X.add x y))) =
            (g (X.posPart x) - g (X.negPart x)) + (g (X.posPart y) - g (X.negPart y))) ∧
    (∀ a x, (g (X.posPart (X.smul a x)) - g (X.negPart (X.smul a x))) =
            a * (g (X.posPart x) - g (X.negPart x))) ∧
    (∀ {x}, X.le X.zero x → g (X.posPart x) - g (X.negPart x) = g x) := by
  have hp0 : ∀ z, X.le X.zero (X.posPart z) := fun z => X.le_sup_right z X.zero
  have hn0 : ∀ z, X.le X.zero (X.negPart z) := fun z => X.le_sup_right (X.neg z) X.zero
  have hg0 : g X.zero = 0 := by
    have := hg_smul (Real.le_refl 0) (X.le_refl X.zero)
    rwa [X.toRealVecSpace.zero_smul, Real.zero_mul] at this
  have hf_diff : ∀ {u v}, X.le X.zero u → X.le X.zero v →
      g (X.posPart (X.add u (X.neg v))) - g (X.negPart (X.add u (X.neg v))) = g u - g v := by
    intro u v hu hv
    let x := X.add u (X.neg v)
    have h1 : X.add (X.posPart x) v = X.add u (X.negPart x) := by
      have hsub := X.posPart_sub_negPart x
      have h2 := congrArg (fun w => X.add (X.add w (X.negPart x)) v) hsub
      have hl : X.add (X.add (X.add (X.posPart x) (X.neg (X.negPart x))) (X.negPart x)) v =
          X.add (X.posPart x) v := by
        rw [X.add_assoc (X.posPart x), X.add_left_neg, X.toRealVecSpace.add_zero]
      have hr : X.add (X.add (X.add u (X.neg v)) (X.negPart x)) v = X.add u (X.negPart x) := by
        rw [X.add_assoc (X.add u (X.neg v)), X.add_comm (X.negPart x) v,
            ← X.add_assoc (X.add u (X.neg v)), X.add_assoc u, X.add_left_neg,
            X.toRealVecSpace.add_zero]
      rw [hl, hr] at h2; exact h2
    have h3 : g (X.posPart x) + g v = g u + g (X.negPart x) := by
      rw [← hg_add (hp0 x) hv, h1, hg_add hu (hn0 x)]
    have h4 := congrArg (fun r => r + (-g (X.negPart x)) + (-g v)) h3
    have hl : g (X.posPart x) + g v + -g (X.negPart x) + -g v = g (X.posPart x) - g (X.negPart x) := by
      rw [Real.add_assoc (g (X.posPart x)), Real.add_comm (g v) (-g (X.negPart x)),
          ← Real.add_assoc (g (X.posPart x)), Real.add_assoc _ (g v),
          Real.add_right_neg, Real.add_zero]; rfl
    have hr : g u + g (X.negPart x) + -g (X.negPart x) + -g v = g u - g v := by
      rw [Real.add_assoc (g u), Real.add_right_neg, Real.add_zero]; rfl
    rw [hl, hr] at h4; exact h4
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hxy : X.add x y =
        X.add (X.add (X.posPart x) (X.posPart y)) (X.neg (X.add (X.negPart x) (X.negPart y))) := by
      rw [X.neg_add, X.add_assoc (X.posPart x), ← X.add_assoc (X.posPart y),
          X.add_comm (X.posPart y) (X.neg (X.negPart x)), X.add_assoc (X.neg (X.negPart x)),
          ← X.add_assoc (X.posPart x), X.posPart_sub_negPart, X.posPart_sub_negPart]
    rw [hxy, hf_diff
      (by have := X.add_le_add (hp0 x) (hp0 y); rwa [X.zero_add] at this)
      (by have := X.add_le_add (hn0 x) (hn0 y); rwa [X.zero_add] at this),
      hg_add (hp0 x) (hp0 y), hg_add (hn0 x) (hn0 y)]
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
        Real.add_assoc (g (X.posPart x)), ← Real.add_assoc (g (X.posPart y)),
        Real.add_comm (g (X.posPart y)) (-g (X.negPart x)),
        Real.add_assoc (-g (X.negPart x)), ← Real.add_assoc]
  · intro a x
    by_cases ha : 0 ≤ a
    · have hax : X.smul a x = X.add (X.smul a (X.posPart x)) (X.neg (X.smul a (X.negPart x))) := by
        rw [← X.toRealVecSpace.smul_neg, ← X.smul_add, X.posPart_sub_negPart]
      rw [hax, hf_diff (X.smul_nonneg ha (hp0 x)) (X.smul_nonneg ha (hn0 x)),
          hg_smul ha (hp0 x), hg_smul ha (hn0 x)]
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg]
    · have ha' : a < 0 := (Real.lt_or_ge a 0).resolve_right ha
      have hna : 0 ≤ -a := by have := Real.neg_le_neg ha'.1; rwa [Real.neg_zero] at this
      have hax : X.smul a x = X.add (X.smul (-a) (X.negPart x)) (X.neg (X.smul (-a) (X.posPart x))) := by
        rw [X.toRealVecSpace.neg_smul, X.toRealVecSpace.neg_smul, X.neg_neg,
            X.add_comm, ← X.toRealVecSpace.smul_neg, ← X.smul_add, X.posPart_sub_negPart]
      rw [hax, hf_diff (X.smul_nonneg hna (hn0 x)) (X.smul_nonneg hna (hp0 x)),
          hg_smul hna (hn0 x), hg_smul hna (hp0 x)]
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_mul, Real.neg_mul, Real.neg_neg,
          Real.left_distrib, Real.mul_neg, Real.add_comm]
  · intro x hx
    have hpos : X.posPart x = x := X.le_antisymm (X.sup_le (X.le_refl _) hx) (X.le_sup_left _ _)
    have hneg : X.negPart x = X.zero :=
      X.le_antisymm (X.sup_le (by have := X.neg_le_neg hx; rwa [X.neg_zero] at this) (X.le_refl _))
                    (X.le_sup_right _ _)
    rw [hpos, hneg, hg0, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]

-- Binary supremum in M_φ via Riesz-Kantorovich formula
noncomputable def supPos (m1 m2 : AMSpaceElem X φ) (x : X.carrier) : Real :=
  if hx : X.le X.zero x then
    Real.sSup (fun r => ∃ y, X.le X.zero y ∧ X.le y x ∧ r = m1.toFun y + m2.toFun (X.add x (X.neg y)))
      ⟨m2.toFun x, X.zero, X.le_refl X.zero, hx,
        by rw [m1.map_zero, Real.zero_add, X.neg_zero, X.toRealVecSpace.add_zero]⟩
      ⟨(amNorm m1 + amNorm m2) * φ.toFun x, fun _ ⟨y, hy0, hyx, hr⟩ => by
        rw [hr]
        have h1 : m1.toFun y ≤ amNorm m1 * φ.toFun y :=
          Real.le_trans (Real.le_abs_self _) (abs_le_amNorm m1 hy0)
        have hdiff : X.le X.zero (X.add x (X.neg y)) := by
          have := X.add_le_add_right hyx (X.neg y); rwa [X.toRealVecSpace.add_right_neg] at this
        have h2 : m2.toFun (X.add x (X.neg y)) ≤ amNorm m2 * φ.toFun (X.add x (X.neg y)) :=
          Real.le_trans (Real.le_abs_self _) (abs_le_amNorm m2 hdiff)
        have hdiff_le : X.le (X.add x (X.neg y)) x := by
          have hny : X.le (X.neg y) X.zero := by have := X.neg_le_neg hy0; rwa [X.neg_zero] at this
          have := X.add_le_add_left hny x; rwa [X.toRealVecSpace.add_zero] at this
        calc m1.toFun y + m2.toFun (X.add x (X.neg y))
            ≤ amNorm m1 * φ.toFun y + amNorm m2 * φ.toFun (X.add x (X.neg y)) := Real.add_le_add h1 h2
          _ ≤ amNorm m1 * φ.toFun x + amNorm m2 * φ.toFun x :=
              Real.add_le_add
                (Real.mul_le_mul_of_nonneg_left (φ.map_le hyx) (amNorm_nonneg m1))
                (Real.mul_le_mul_of_nonneg_left (φ.map_le hdiff_le) (amNorm_nonneg m2))
          _ = (amNorm m1 + amNorm m2) * φ.toFun x := (Real.right_distrib _ _ _).symm⟩
  else 0

theorem supPos_le_of_forall {m1 m2 : AMSpaceElem X φ} {x : X.carrier} (hx : X.le X.zero x)
    {M : Real} (hM : ∀ y, X.le X.zero y → X.le y x → m1.toFun y + m2.toFun (X.add x (X.neg y)) ≤ M) :
    supPos m1 m2 x ≤ M := by
  unfold supPos; rw [dite_eq_left hx]
  exact Real.sSup_le fun _ ⟨y, hy0, hyx, hr⟩ => hr ▸ hM y hy0 hyx

theorem le_supPos {m1 m2 : AMSpaceElem X φ} {x y : X.carrier} (hx : X.le X.zero x)
    (hy0 : X.le X.zero y) (hyx : X.le y x) :
    m1.toFun y + m2.toFun (X.add x (X.neg y)) ≤ supPos m1 m2 x := by
  unfold supPos; rw [dite_eq_left hx]
  exact Real.le_sSup ⟨y, hy0, hyx, rfl⟩

theorem supPos_add (m1 m2 : AMSpaceElem X φ) {x1 x2 : X.carrier}
    (hx1 : X.le X.zero x1) (hx2 : X.le X.zero x2) :
    supPos m1 m2 (X.add x1 x2) = supPos m1 m2 x1 + supPos m1 m2 x2 := by
  have hx12 : X.le X.zero (X.add x1 x2) := by
    have := X.add_le_add hx1 hx2; rwa [X.zero_add] at this
  apply Real.le_antisymm
  · apply supPos_le_of_forall hx12
    intro y hy0 hyx
    rcases X.riesz_decomp hy0 hx1 hx2 hyx with ⟨y1, y2, hy10, hy1x, hy20, hy2x, hysum⟩
    have hdiff : X.add (X.add x1 x2) (X.neg y) =
        X.add (X.add x1 (X.neg y1)) (X.add x2 (X.neg y2)) := by
      rw [← hysum, X.neg_add, X.add_assoc x1, ← X.add_assoc x2,
          X.add_comm x2 (X.neg y1), X.add_assoc (X.neg y1), ← X.add_assoc x1]
    rw [hdiff, ← hysum, m1.map_add, m2.map_add]
    have hrearr : (m1.toFun y1 + m1.toFun y2) + (m2.toFun (X.add x1 (X.neg y1)) + m2.toFun (X.add x2 (X.neg y2))) =
        (m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1))) + (m1.toFun y2 + m2.toFun (X.add x2 (X.neg y2))) := by
      rw [Real.add_assoc (m1.toFun y1), ← Real.add_assoc (m1.toFun y2),
          Real.add_comm (m1.toFun y2) (m2.toFun (X.add x1 (X.neg y1))),
          Real.add_assoc (m2.toFun (X.add x1 (X.neg y1))), ← Real.add_assoc (m1.toFun y1)]
    rw [hrearr]
    exact Real.add_le_add (le_supPos hx1 hy10 hy1x) (le_supPos hx2 hy20 hy2x)
  · -- supPos x1 + supPos x2 ≤ supPos (x1 + x2)
    have h1 : ∀ y1, X.le X.zero y1 → X.le y1 x1 →
        m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1)) + supPos m1 m2 x2 ≤ supPos m1 m2 (X.add x1 x2) := by
      intro y1 hy10 hy1x
      have h2 : supPos m1 m2 x2 ≤
          supPos m1 m2 (X.add x1 x2) - (m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1))) := by
        apply supPos_le_of_forall hx2
        intro y2 hy20 hy2x
        have hsum := le_supPos (m1 := m1) (m2 := m2) hx12
          (by have := X.add_le_add hy10 hy20; rwa [X.zero_add] at this)
          (X.add_le_add hy1x hy2x)
        have hdiff : X.add (X.add x1 x2) (X.neg (X.add y1 y2)) =
            X.add (X.add x1 (X.neg y1)) (X.add x2 (X.neg y2)) := by
          rw [X.neg_add, X.add_assoc x1, ← X.add_assoc x2,
              X.add_comm x2 (X.neg y1), X.add_assoc (X.neg y1), ← X.add_assoc x1]
        rw [hdiff, m1.map_add, m2.map_add] at hsum
        have hrearr : (m1.toFun y1 + m1.toFun y2) + (m2.toFun (X.add x1 (X.neg y1)) + m2.toFun (X.add x2 (X.neg y2))) =
            (m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1))) + (m1.toFun y2 + m2.toFun (X.add x2 (X.neg y2))) := by
          rw [Real.add_assoc (m1.toFun y1), ← Real.add_assoc (m1.toFun y2),
              Real.add_comm (m1.toFun y2) (m2.toFun (X.add x1 (X.neg y1))),
              Real.add_assoc (m2.toFun (X.add x1 (X.neg y1))), ← Real.add_assoc (m1.toFun y1)]
        rw [hrearr] at hsum
        have := Real.add_le_add_right hsum (-(m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1))))
        rw [Real.add_comm (m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1))),
            Real.add_assoc, Real.add_right_neg, Real.add_zero] at this
        exact this
      have := Real.add_le_add_left h2 (m1.toFun y1 + m2.toFun (X.add x1 (X.neg y1)))
      rwa [Real.sub_eq_add_neg, Real.add_comm (supPos m1 m2 (X.add x1 x2)),
           ← Real.add_assoc, Real.add_right_neg, Real.zero_add] at this
    have h3 : supPos m1 m2 x1 ≤ supPos m1 m2 (X.add x1 x2) - supPos m1 m2 x2 := by
      apply supPos_le_of_forall hx1
      intro y1 hy10 hy1x
      have := Real.add_le_add_right (h1 y1 hy10 hy1x) (-supPos m1 m2 x2)
      rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at this
    have := Real.add_le_add_right h3 (supPos m1 m2 x2)
    rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this

theorem supPos_smul (m1 m2 : AMSpaceElem X φ) {a : Real} {x : X.carrier}
    (ha : 0 ≤ a) (hx : X.le X.zero x) :
    supPos m1 m2 (X.smul a x) = a * supPos m1 m2 x := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [X.toRealVecSpace.zero_smul, Real.zero_mul]
    apply Real.le_antisymm
    · apply supPos_le_of_forall (X.le_refl X.zero)
      intro y hy0 hyx
      have hy : y = X.zero := X.le_antisymm hyx hy0
      rw [hy, X.neg_zero, X.zero_add, m1.map_zero, m2.map_zero, Real.add_zero]
      exact Real.le_refl 0
    · have := le_supPos (m1 := m1) (m2 := m2) (X.le_refl X.zero) (X.le_refl X.zero) (X.le_refl X.zero)
      rwa [X.neg_zero, X.zero_add, m1.map_zero, m2.map_zero, Real.add_zero] at this
  · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
    have hinv : 0 < Real.inv a := Real.inv_pos hap
    apply Real.le_antisymm
    · apply supPos_le_of_forall (X.smul_nonneg ha hx)
      intro y hy0 hyx
      let y' := X.smul (Real.inv a) y
      have hy'0 : X.le X.zero y' := X.smul_nonneg hinv.1 hy0
      have hy'x : X.le y' x := by
        have := X.smul_le_smul_of_nonneg hinv.1 hyx
        rwa [← X.mul_smul, Real.mul_comm, Real.mul_inv_cancel ha0, X.one_smul] at this
      have h1 := Real.mul_le_mul_of_nonneg_left (le_supPos (m1 := m1) (m2 := m2) hx hy'0 hy'x) ha
      rw [Real.left_distrib, ← m1.map_smul, ← m2.map_smul,
          ← X.mul_smul, Real.mul_inv_cancel ha0, X.one_smul,
          X.smul_add, X.toRealVecSpace.smul_neg, ← X.mul_smul,
          Real.mul_inv_cancel ha0, X.one_smul] at h1
      exact h1
    · have h1 : supPos m1 m2 x ≤ Real.inv a * supPos m1 m2 (X.smul a x) := by
        apply supPos_le_of_forall hx
        intro y hy0 hyx
        have h2 := le_supPos (m1 := m1) (m2 := m2) (X.smul_nonneg ha hx)
          (X.smul_nonneg ha hy0) (X.smul_le_smul_of_nonneg ha hyx)
        have h3 := Real.mul_le_mul_of_nonneg_left h2 hinv.1
        rw [← X.toRealVecSpace.smul_neg, ← X.smul_add, m1.map_smul, m2.map_smul,
            ← Real.left_distrib, ← Real.mul_assoc, Real.mul_comm (Real.inv a) a,
            Real.mul_inv_cancel ha0, Real.one_mul] at h3
        exact h3
      have h2 := Real.mul_le_mul_of_nonneg_left h1 ha
      rwa [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul] at h2

noncomputable def sup (m1 m2 : AMSpaceElem X φ) : AMSpaceElem X φ :=
  let h := extend_from_cone (supPos m1 m2) (supPos_add m1 m2) (supPos_smul m1 m2)
  { toFun x := supPos m1 m2 (X.posPart x) - supPos m1 m2 (X.negPart x)
    map_add := h.1
    map_smul := h.2.1
    dom_bound := by
      refine ⟨Real.max (amNorm m1) (amNorm m2),
        Real.le_trans (amNorm_nonneg m1) (Real.le_max_left _ _), fun x hx => ?_⟩
      rw [h.2.2 hx, Real.abs_le]
      constructor
      · have hle : m1.toFun x ≤ supPos m1 m2 x := by
          have := le_supPos (m1 := m1) (m2 := m2) hx hx (X.le_refl x)
          rwa [X.toRealVecSpace.add_right_neg, m2.map_zero, Real.add_zero] at this
        have h1 : -(amNorm m1 * φ.toFun x) ≤ m1.toFun x := (Real.abs_le.mp (abs_le_amNorm m1 hx)).1
        have h2 : -(Real.max (amNorm m1) (amNorm m2) * φ.toFun x) ≤ -(amNorm m1 * φ.toFun x) :=
          Real.neg_le_neg (Real.mul_le_mul_of_nonneg_right (Real.le_max_left _ _) (φ.map_nonneg hx))
        exact Real.le_trans (Real.le_trans h2 h1) hle
      · apply supPos_le_of_forall hx
        intro y hy0 hyx
        have hdiff : X.le X.zero (X.add x (X.neg y)) := by
          have := X.add_le_add_right hyx (X.neg y); rwa [X.toRealVecSpace.add_right_neg] at this
        have h1 : m1.toFun y ≤ Real.max (amNorm m1) (amNorm m2) * φ.toFun y :=
          Real.le_trans (Real.le_trans (Real.le_abs_self _) (abs_le_amNorm m1 hy0))
            (Real.mul_le_mul_of_nonneg_right (Real.le_max_left _ _) (φ.map_nonneg hy0))
        have h2 : m2.toFun (X.add x (X.neg y)) ≤ Real.max (amNorm m1) (amNorm m2) * φ.toFun (X.add x (X.neg y)) :=
          Real.le_trans (Real.le_trans (Real.le_abs_self _) (abs_le_amNorm m2 hdiff))
            (Real.mul_le_mul_of_nonneg_right (Real.le_max_right _ _) (φ.map_nonneg hdiff))
        calc m1.toFun y + m2.toFun (X.add x (X.neg y))
            ≤ Real.max (amNorm m1) (amNorm m2) * φ.toFun y +
              Real.max (amNorm m1) (amNorm m2) * φ.toFun (X.add x (X.neg y)) := Real.add_le_add h1 h2
          _ = Real.max (amNorm m1) (amNorm m2) * (φ.toFun y + φ.toFun (X.add x (X.neg y))) :=
              (Real.left_distrib _ _ _).symm
          _ = Real.max (amNorm m1) (amNorm m2) * φ.toFun x := by
              rw [← φ.map_add, X.add_comm y, X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero] }

theorem sup_apply_nonneg (m1 m2 : AMSpaceElem X φ) {x : X.carrier} (hx : X.le X.zero x) :
    (sup m1 m2).toFun x = supPos m1 m2 x :=
  (extend_from_cone (supPos m1 m2) (supPos_add m1 m2) (supPos_smul m1 m2)).2.2 hx

theorem le_sup_left (m1 m2 : AMSpaceElem X φ) : le m1 (sup m1 m2) := fun x hx => by
  rw [sup_apply_nonneg m1 m2 hx]
  have := le_supPos (m1 := m1) (m2 := m2) hx hx (X.le_refl x)
  rwa [X.toRealVecSpace.add_right_neg, m2.map_zero, Real.add_zero] at this

theorem le_sup_right (m1 m2 : AMSpaceElem X φ) : le m2 (sup m1 m2) := fun x hx => by
  rw [sup_apply_nonneg m1 m2 hx]
  have := le_supPos (m1 := m1) (m2 := m2) hx (X.le_refl X.zero) hx
  rwa [m1.map_zero, Real.zero_add, X.neg_zero, X.toRealVecSpace.add_zero] at this

theorem sup_le {m1 m2 m3 : AMSpaceElem X φ} (h1 : le m1 m3) (h2 : le m2 m3) :
    le (sup m1 m2) m3 := fun x hx => by
  rw [sup_apply_nonneg m1 m2 hx]
  apply supPos_le_of_forall hx
  intro y hy0 hyx
  have hdiff : X.le X.zero (X.add x (X.neg y)) := by
    have := X.add_le_add_right hyx (X.neg y); rwa [X.toRealVecSpace.add_right_neg] at this
  calc m1.toFun y + m2.toFun (X.add x (X.neg y))
      ≤ m3.toFun y + m3.toFun (X.add x (X.neg y)) := Real.add_le_add (h1 y hy0) (h2 _ hdiff)
    _ = m3.toFun x := by
        rw [← m3.map_add, X.add_comm y, X.add_assoc, X.add_left_neg, X.toRealVecSpace.add_zero]

noncomputable def inf (m1 m2 : AMSpaceElem X φ) : AMSpaceElem X φ :=
  neg (sup (neg m1) (neg m2))

noncomputable def posPart (m : AMSpaceElem X φ) : AMSpaceElem X φ := sup m zero
noncomputable def negPart (m : AMSpaceElem X φ) : AMSpaceElem X φ := sup (neg m) zero
noncomputable def abs (m : AMSpaceElem X φ) : AMSpaceElem X φ := sup m (neg m)

-- Monotone sequential supremum in M_φ (for band projections P_u(m) = sup_n (m ∧ n • u))
noncomputable def supSeqPos (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hub : ∀ n, le (f n) u) (x : X.carrier) : Real :=
  if hx : X.le X.zero x then
    Real.sSup (fun r => ∃ n : Nat, r = (f n).toFun x)
      ⟨(f 0).toFun x, 0, rfl⟩
      ⟨u.toFun x, fun _ ⟨n, hr⟩ => hr ▸ hub n x hx⟩
  else 0

theorem le_supSeqPos {f : Nat → AMSpaceElem X φ} {u : AMSpaceElem X φ}
    {hub : ∀ n, le (f n) u} {x : X.carrier} (hx : X.le X.zero x) (n : Nat) :
    (f n).toFun x ≤ supSeqPos f u hub x := by
  unfold supSeqPos; rw [dite_eq_left hx]; exact Real.le_sSup ⟨n, rfl⟩

theorem supSeqPos_le {f : Nat → AMSpaceElem X φ} {u : AMSpaceElem X φ}
    {hub : ∀ n, le (f n) u} {x : X.carrier} (hx : X.le X.zero x)
    {M : Real} (hM : ∀ n, (f n).toFun x ≤ M) :
    supSeqPos f u hub x ≤ M := by
  unfold supSeqPos; rw [dite_eq_left hx]
  exact Real.sSup_le fun _ ⟨n, hr⟩ => hr ▸ hM n

theorem supSeqPos_add (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hmono : ∀ n, le (f n) (f (n + 1))) (hub : ∀ n, le (f n) u)
    {x1 x2 : X.carrier} (hx1 : X.le X.zero x1) (hx2 : X.le X.zero x2) :
    supSeqPos f u hub (X.add x1 x2) = supSeqPos f u hub x1 + supSeqPos f u hub x2 := by
  have hx12 : X.le X.zero (X.add x1 x2) := by
    have := X.add_le_add hx1 hx2; rwa [X.zero_add] at this
  have hmono_le : ∀ {i j}, i ≤ j → le (f i) (f j) := by
    intro i j hij
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      rw [hi]; exact le_refl _
    | succ k ih =>
      by_cases h : i ≤ k
      · exact le_trans (ih h) (hmono k)
      · have hi : i = k + 1 := by omega
        rw [hi]; exact le_refl _
  apply Real.le_antisymm
  · apply supSeqPos_le hx12; intro n
    rw [(f n).map_add]
    exact Real.add_le_add (le_supSeqPos hx1 n) (le_supSeqPos hx2 n)
  · have h1 : ∀ n : Nat, (f n).toFun x1 + supSeqPos f u hub x2 ≤ supSeqPos f u hub (X.add x1 x2) := by
      intro n
      have h2 : supSeqPos f u hub x2 ≤ supSeqPos f u hub (X.add x1 x2) - (f n).toFun x1 := by
        apply supSeqPos_le hx2; intro m
        let k := if n ≤ m then m else n
        have hnk : n ≤ k := by dsimp only [k]; split <;> omega
        have hmk : m ≤ k := by dsimp only [k]; split <;> omega
        have hsum : (f n).toFun x1 + (f m).toFun x2 ≤ (f k).toFun (X.add x1 x2) := by
          rw [(f k).map_add]
          exact Real.add_le_add (hmono_le hnk x1 hx1) (hmono_le hmk x2 hx2)
        have hle := Real.le_trans hsum (le_supSeqPos (hub := hub) hx12 k)
        have := Real.add_le_add_right hle (-(f n).toFun x1)
        rwa [Real.add_comm ((f n).toFun x1), Real.add_assoc, Real.add_right_neg, Real.add_zero] at this
      have := Real.add_le_add_left h2 ((f n).toFun x1)
      rwa [Real.sub_eq_add_neg, Real.add_comm (supSeqPos f u hub (X.add x1 x2)),
           ← Real.add_assoc, Real.add_right_neg, Real.zero_add] at this
    have h3 : supSeqPos f u hub x1 ≤ supSeqPos f u hub (X.add x1 x2) - supSeqPos f u hub x2 := by
      apply supSeqPos_le hx1; intro n
      have := Real.add_le_add_right (h1 n) (-supSeqPos f u hub x2)
      rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at this
    have := Real.add_le_add_right h3 (supSeqPos f u hub x2)
    rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this

theorem supSeqPos_smul (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hub : ∀ n, le (f n) u) {a : Real} {x : X.carrier}
    (ha : 0 ≤ a) (hx : X.le X.zero x) :
    supSeqPos f u hub (X.smul a x) = a * supSeqPos f u hub x := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [X.toRealVecSpace.zero_smul, Real.zero_mul]
    apply Real.le_antisymm
    · apply supSeqPos_le (X.le_refl X.zero); intro n; rw [(f n).map_zero]; exact Real.le_refl 0
    · have h0 := le_supSeqPos (f := f) (hub := hub) (X.le_refl X.zero) 0
      rwa [(f 0).map_zero] at h0
  · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
    have hinv : 0 < Real.inv a := Real.inv_pos hap
    apply Real.le_antisymm
    · apply supSeqPos_le (X.smul_nonneg ha hx); intro n
      rw [(f n).map_smul]
      exact Real.mul_le_mul_of_nonneg_left (le_supSeqPos hx n) ha
    · have h1 : supSeqPos f u hub x ≤ Real.inv a * supSeqPos f u hub (X.smul a x) := by
        apply supSeqPos_le hx; intro n
        have h2 := Real.mul_le_mul_of_nonneg_left
          (le_supSeqPos (f := f) (hub := hub) (X.smul_nonneg ha hx) n) hinv.1
        rw [(f n).map_smul, ← Real.mul_assoc, Real.mul_comm (Real.inv a) a,
            Real.mul_inv_cancel ha0, Real.one_mul] at h2
        exact h2
      have h2 := Real.mul_le_mul_of_nonneg_left h1 ha
      rwa [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul] at h2

noncomputable def supSeq (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hmono : ∀ n, le (f n) (f (n + 1))) (hub : ∀ n, le (f n) u) : AMSpaceElem X φ :=
  let h := extend_from_cone (supSeqPos f u hub) (supSeqPos_add f u hmono hub) (supSeqPos_smul f u hub)
  { toFun x := supSeqPos f u hub (X.posPart x) - supSeqPos f u hub (X.negPart x)
    map_add := h.1
    map_smul := h.2.1
    dom_bound := by
      refine ⟨Real.max (amNorm (f 0)) (amNorm u),
        Real.le_trans (amNorm_nonneg (f 0)) (Real.le_max_left _ _), fun x hx => ?_⟩
      rw [h.2.2 hx, Real.abs_le]
      have hlow : (f 0).toFun x ≤ supSeqPos f u hub x := by
        unfold supSeqPos; rw [dite_eq_left hx]; exact Real.le_sSup ⟨0, rfl⟩
      have hhigh : supSeqPos f u hub x ≤ u.toFun x := by
        unfold supSeqPos; rw [dite_eq_left hx]
        exact Real.sSup_le fun _ ⟨n, hr⟩ => hr ▸ hub n x hx
      constructor
      · have h1 := (Real.abs_le.mp (abs_le_amNorm (f 0) hx)).1
        have h2 := Real.neg_le_neg (Real.mul_le_mul_of_nonneg_right
          (Real.le_max_left (amNorm (f 0)) (amNorm u)) (φ.map_nonneg hx))
        exact Real.le_trans (Real.le_trans h2 h1) hlow
      · have h1 := Real.le_trans (Real.le_abs_self _) (abs_le_amNorm u hx)
        have h2 := Real.mul_le_mul_of_nonneg_right
          (Real.le_max_right (amNorm (f 0)) (amNorm u)) (φ.map_nonneg hx)
        exact Real.le_trans hhigh (Real.le_trans h1 h2) }

theorem le_supSeq (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hmono : ∀ n, le (f n) (f (n + 1))) (hub : ∀ n, le (f n) u) (n : Nat) :
    le (f n) (supSeq f u hmono hub) := fun x hx => by
  have heq := (extend_from_cone (supSeqPos f u hub) (supSeqPos_add f u hmono hub) (supSeqPos_smul f u hub)).2.2 hx
  show (f n).toFun x ≤ (supSeq f u hmono hub).toFun x
  unfold supSeq; dsimp only
  rw [heq]; exact le_supSeqPos hx n

theorem supSeq_le (f : Nat → AMSpaceElem X φ) (u : AMSpaceElem X φ)
    (hmono : ∀ n, le (f n) (f (n + 1))) (hub : ∀ n, le (f n) u)
    {v : AMSpaceElem X φ} (hv : ∀ n, le (f n) v) :
    le (supSeq f u hmono hub) v := fun x hx => by
  have heq := (extend_from_cone (supSeqPos f u hub) (supSeqPos_add f u hmono hub) (supSeqPos_smul f u hub)).2.2 hx
  show (supSeq f u hmono hub).toFun x ≤ v.toFun x
  unfold supSeq; dsimp only
  rw [heq]; exact supSeqPos_le hx (fun n => hv n x hx)

end AMSpaceElem

-- Tail ultrafilter on Nat and Cauchy completeness of Real
def natTailFilter : Filter Nat where
  sets A := ∃ N : Nat, ∀ n, N ≤ n → A n
  univ_mem := ⟨0, fun _ _ => trivial⟩
  empty_not_mem := fun ⟨N, hN⟩ => hN N (Nat.le_refl N)
  inter_mem := fun ⟨N1, h1⟩ ⟨N2, h2⟩ =>
    ⟨if N1 ≤ N2 then N2 else N1, fun n hn =>
      ⟨h1 n (by split at hn <;> omega), h2 n (by split at hn <;> omega)⟩⟩
  upward := fun hsub ⟨N, hN⟩ => ⟨N, fun n hn => hsub n (hN n hn)⟩

theorem real_cauchy_converges (a : Nat → Real)
    (hcauchy : ∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Real.abs (a m - a n) ≤ eps) :
    ∃ L : Real, ∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n → Real.abs (a n - L) ≤ eps := by
  -- First show a is bounded
  rcases hcauchy 1 Real.zero_lt_one with ⟨N0, hN0⟩
  have hfin_bdd : ∀ k : Nat, ∃ M : Real, 0 ≤ M ∧ ∀ n, n ≤ k → Real.abs (a n) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨Real.abs (a 0), Real.abs_nonneg _, fun n hn => by
        have : n = 0 := by omega
        rw [this]; exact Real.le_refl _⟩
    | succ m ih =>
      rcases ih with ⟨M, hM0, hM⟩
      refine ⟨Real.max M (Real.abs (a (m + 1))), Real.le_trans hM0 (Real.le_max_left _ _), fun n hn => ?_⟩
      by_cases hnm : n ≤ m
      · exact Real.le_trans (hM n hnm) (Real.le_max_left _ _)
      · have : n = m + 1 := by omega
        rw [this]; exact Real.le_max_right _ _
  rcases hfin_bdd N0 with ⟨M0, hM0_nn, hM0⟩
  let B := Real.max M0 (Real.abs (a N0) + 1)
  have hB : ∀ n : Nat, Real.abs (a n) ≤ B := fun n => by
    by_cases hn : n ≤ N0
    · exact Real.le_trans (hM0 n hn) (Real.le_max_left _ _)
    · have hge : N0 ≤ n := by omega
      have h1 := hN0 n N0 hge (Nat.le_refl N0)
      have h2 : a n = (a n - a N0) + a N0 := by
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero]
      have h3 : Real.abs (a n) ≤ Real.abs (a n - a N0) + Real.abs (a N0) := by
        have := Real.abs_add (a n - a N0) (a N0); rwa [← h2] at this
      have h4 : Real.abs (a n) ≤ Real.abs (a N0) + 1 := by
        rw [Real.add_comm (Real.abs (a N0))]
        exact Real.le_trans h3 (Real.add_le_add_right h1 _)
      exact Real.le_trans h4 (Real.le_max_right _ _)
  rcases ultrafilter_extends natTailFilter with ⟨U, hU_tail, hU⟩
  let L := ulim U hU a (-B) B
    (fun n => (Real.abs_le.mp (hB n)).1)
    (fun n => (Real.abs_le.mp (hB n)).2)
  refine ⟨L, fun eps heps => ?_⟩
  rcases hcauchy eps heps with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.abs_le]
  have h1 : ∀ m, N ≤ m → a n - eps ≤ a m ∧ a m ≤ a n + eps := fun m hm => by
    have hdiff := Real.abs_le.mp (hN m n hm hn)
    constructor
    · have := Real.add_le_add_right hdiff.1 (a n)
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero,
          Real.add_comm (-eps)] at this
      exact this
    · have := Real.add_le_add_right hdiff.2 (a n)
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero,
          Real.add_comm eps] at this
      exact this
  have hlow : a n - eps ≤ L :=
    ulim_ge_of_mem (hU_tail _ ⟨N, fun m hm => (h1 m hm).1⟩)
  have hhigh : L ≤ a n + eps :=
    ulim_le_of_mem (hU_tail _ ⟨N, fun m hm => (h1 m hm).2⟩)
  constructor
  · have := Real.add_le_add_right (Real.add_le_add_right hhigh (-L)) (-eps)
    rw [Real.add_right_neg, Real.zero_add, Real.add_assoc (a n),
        Real.add_comm eps (-L), ← Real.add_assoc (a n), Real.add_assoc _ eps,
        Real.add_right_neg, Real.add_zero] at this
    exact this
  · have := Real.add_le_add_right (Real.add_le_add_right hlow (-L)) eps
    rw [Real.sub_eq_add_neg, Real.add_assoc (a n), Real.add_comm (-eps) (-L),
        ← Real.add_assoc (a n), Real.add_assoc _ (-eps), Real.add_left_neg, Real.add_zero,
        Real.add_right_neg, Real.zero_add] at this
    exact this

-- Package AMSpaceElem X φ as a real BanachLattice
noncomputable abbrev amSpaceBL (X : BanachLattice.{u}) (φ : PosNormFunc X) : BanachLattice.{u} where
  carrier := AMSpaceElem X φ
  zero := AMSpaceElem.zero
  add := AMSpaceElem.add
  neg := AMSpaceElem.neg
  smul := AMSpaceElem.smul
  add_comm m1 m2 := AMSpaceElem.ext fun x => Real.add_comm _ _
  add_assoc m1 m2 m3 := AMSpaceElem.ext fun x => Real.add_assoc _ _ _
  zero_add m := AMSpaceElem.ext fun x => Real.zero_add _
  add_left_neg m := AMSpaceElem.ext fun x => Real.add_left_neg _
  one_smul m := AMSpaceElem.ext fun x => Real.one_mul _
  mul_smul a b m := AMSpaceElem.ext fun x => Real.mul_assoc _ _ _
  smul_add a m1 m2 := AMSpaceElem.ext fun x => Real.left_distrib _ _ _
  add_smul a b m := AMSpaceElem.ext fun x => Real.right_distrib _ _ _
  le := AMSpaceElem.le
  le_refl := AMSpaceElem.le_refl
  le_antisymm := AMSpaceElem.le_antisymm
  le_trans := AMSpaceElem.le_trans
  add_le_add_right h m3 x hx := Real.add_le_add_right (h x hx) _
  smul_nonneg ha hm x hx := Real.mul_nonneg ha (hm x hx)
  sup := AMSpaceElem.sup
  le_sup_left := AMSpaceElem.le_sup_left
  le_sup_right := AMSpaceElem.le_sup_right
  sup_le := AMSpaceElem.sup_le
  norm := AMSpaceElem.amNorm
  norm_nonneg := AMSpaceElem.amNorm_nonneg
  norm_eq_zero {m} hm := by
    apply AMSpaceElem.ext_nonneg; intro x hx
    have h1 := AMSpaceElem.abs_le_amNorm m hx
    rw [hm, Real.zero_mul] at h1
    have h2 := Real.abs_le.mp h1
    rw [Real.neg_zero] at h2
    exact Real.le_antisymm h2.2 h2.1
  norm_smul a m := by
    apply Real.le_antisymm
    · apply AMSpaceElem.amNorm_le _ (Real.mul_nonneg (Real.abs_nonneg a) (AMSpaceElem.amNorm_nonneg m))
      intro x hx
      show Real.abs (a * m.toFun x) ≤ Real.abs a * AMSpaceElem.amNorm m * φ.toFun x
      rw [Real.abs_mul, Real.mul_assoc]
      exact Real.mul_le_mul_of_nonneg_left (AMSpaceElem.abs_le_amNorm m hx) (Real.abs_nonneg a)
    · by_cases ha : a = 0
      · subst ha; rw [Real.abs_of_nonneg (Real.le_refl 0), Real.zero_mul]
        exact AMSpaceElem.amNorm_nonneg _
      · have hap : 0 < Real.abs a := ⟨Real.abs_nonneg a, fun h0 => ha (by
          have h1 := Real.abs_le.mp (Real.le_refl (Real.abs a))
          rw [← h0, Real.neg_zero] at h1; exact Real.le_antisymm h1.2 h1.1)⟩
        have h1 : AMSpaceElem.amNorm m ≤ Real.inv (Real.abs a) * AMSpaceElem.amNorm (AMSpaceElem.smul a m) := by
          apply AMSpaceElem.amNorm_le _ (Real.mul_nonneg (Real.inv_pos hap).1 (AMSpaceElem.amNorm_nonneg _))
          intro x hx
          have h2 := AMSpaceElem.abs_le_amNorm (AMSpaceElem.smul a m) hx
          change Real.abs (a * m.toFun x) ≤ _ at h2
          rw [Real.abs_mul] at h2
          have h3 := Real.mul_le_mul_of_nonneg_left h2 (Real.inv_pos hap).1
          rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.abs a)),
              Real.mul_inv_cancel (Ne.symm hap.2), Real.one_mul, ← Real.mul_assoc] at h3
          exact h3
        have h2 := Real.mul_le_mul_of_nonneg_left h1 hap.1
        rwa [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hap.2), Real.one_mul] at h2
  norm_add_le m1 m2 := by
    apply AMSpaceElem.amNorm_le _
      (by simpa [Real.add_zero] using Real.add_le_add (AMSpaceElem.amNorm_nonneg m1) (AMSpaceElem.amNorm_nonneg m2))
    intro x hx
    show Real.abs (m1.toFun x + m2.toFun x) ≤ (AMSpaceElem.amNorm m1 + AMSpaceElem.amNorm m2) * φ.toFun x
    rw [Real.right_distrib]
    exact Real.le_trans (Real.abs_add _ _) (Real.add_le_add (AMSpaceElem.abs_le_amNorm m1 hx) (AMSpaceElem.abs_le_amNorm m2 hx))
  norm_mono_abs {m1 m2} hle := by
    -- |m1|(x) ≤ |m2|(x) ≤ amNorm m2 * φ(x) on X_+!
    apply AMSpaceElem.amNorm_le _ (AMSpaceElem.amNorm_nonneg m2)
    intro x hx
    have hm1_le : Real.abs (m1.toFun x) ≤ (AMSpaceElem.sup m1 (AMSpaceElem.neg m1)).toFun x := by
      rw [Real.abs_le]
      constructor
      · have h1 := AMSpaceElem.le_sup_right m1 (AMSpaceElem.neg m1) x hx
        change -(m1.toFun x) ≤ _ at h1
        have := Real.neg_le_neg h1; rwa [Real.neg_neg] at this
      · exact AMSpaceElem.le_sup_left m1 (AMSpaceElem.neg m1) x hx
    have hm2_le : (AMSpaceElem.sup m2 (AMSpaceElem.neg m2)).toFun x ≤ AMSpaceElem.amNorm m2 * φ.toFun x := by
      have hsub : AMSpaceElem.le (AMSpaceElem.sup m2 (AMSpaceElem.neg m2))
          (AMSpaceElem.smul (AMSpaceElem.amNorm m2) AMSpaceElem.unit) := by
        apply AMSpaceElem.sup_le
        · intro z hz; exact Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm m2 hz)
        · intro z hz; exact Real.le_trans (Real.neg_le_abs_self _) (AMSpaceElem.abs_le_amNorm m2 hz)
      exact hsub x hx
    exact Real.le_trans hm1_le (Real.le_trans (hle x hx) hm2_le)
  complete s hs := by
    -- Pointwise Cauchy on X_+, hence on all of X
    have hp_cauchy : ∀ x : X.carrier, ∀ eps : Real, 0 < eps →
        ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Real.abs ((s m).toFun x - (s n).toFun x) ≤ eps := by
      intro x eps heps
      by_cases hfx : φ.toFun (X.abs x) = 0
      · refine ⟨0, fun m n _ _ => ?_⟩
        have hpos : Real.abs ((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) = 0 := by
          have h1 := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n)))
            (x := X.posPart x) (X.le_sup_right x X.zero)
          have hfp0 : φ.toFun (X.posPart x) = 0 := Real.le_antisymm
            (hfx ▸ φ.map_le (by
              rw [← X.posPart_add_negPart]
              have := X.add_le_add_left (X.le_sup_right (X.neg x) X.zero) (X.posPart x)
              rwa [X.toRealVecSpace.add_zero] at this))
            (φ.map_nonneg (X.le_sup_right x X.zero))
          rw [hfp0, Real.mul_zero] at h1
          exact Real.le_antisymm h1 (Real.abs_nonneg _)
        have hneg : Real.abs ((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)) = 0 := by
          have h1 := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n)))
            (x := X.negPart x) (X.le_sup_right (X.neg x) X.zero)
          have hfn0 : φ.toFun (X.negPart x) = 0 := Real.le_antisymm
            (hfx ▸ φ.map_le (by
              rw [← X.posPart_add_negPart]
              have := X.add_le_add_right (X.le_sup_right x X.zero) (X.negPart x)
              rwa [X.zero_add] at this))
            (φ.map_nonneg (X.le_sup_right (X.neg x) X.zero))
          rw [hfn0, Real.mul_zero] at h1
          exact Real.le_antisymm h1 (Real.abs_nonneg _)
        have hdiff : (s m).toFun x - (s n).toFun x =
            ((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
            -((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)) := by
          have hm_eq : (s m).toFun x = (s m).toFun (X.posPart x) + -((s m).toFun (X.negPart x)) := by
            have := congrArg (s m).toFun (X.posPart_sub_negPart x)
            rw [(s m).map_add, (s m).map_neg] at this; exact this.symm
          have hn_eq : (s n).toFun x = (s n).toFun (X.posPart x) + -((s n).toFun (X.negPart x)) := by
            have := congrArg (s n).toFun (X.posPart_sub_negPart x)
            rw [(s n).map_add, (s n).map_neg] at this; exact this.symm
          rw [hm_eq, hn_eq, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.neg_add, Real.neg_add, Real.neg_neg]
          rw [Real.add_assoc ((s m).toFun (X.posPart x)),
              ← Real.add_assoc (-((s m).toFun (X.negPart x))),
              Real.add_comm (-((s m).toFun (X.negPart x))) (-((s n).toFun (X.posPart x))),
              Real.add_assoc (-((s n).toFun (X.posPart x))),
              ← Real.add_assoc ((s m).toFun (X.posPart x))]
        rw [hdiff]
        calc Real.abs (((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
              -((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)))
            ≤ Real.abs ((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
              Real.abs (-((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x))) := Real.abs_add _ _
          _ = 0 := by rw [Real.abs_neg, hpos, hneg, Real.add_zero]
          _ ≤ eps := heps.1
      · have hfp : 0 < φ.toFun (X.abs x) := ⟨φ.map_nonneg (X.abs_nonneg x), Ne.symm hfx⟩
        rcases hs (eps * Real.inv (φ.toFun (X.abs x))) (Real.mul_pos heps (Real.inv_pos hfp)) with ⟨N, hN⟩
        refine ⟨N, fun m n hm hn => ?_⟩
        have hpos := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n)))
          (x := X.posPart x) (X.le_sup_right x X.zero)
        have hneg := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n)))
          (x := X.negPart x) (X.le_sup_right (X.neg x) X.zero)
        have hdiff : (s m).toFun x - (s n).toFun x =
            ((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
            -((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)) := by
          have hm_eq : (s m).toFun x = (s m).toFun (X.posPart x) + -((s m).toFun (X.negPart x)) := by
            have := congrArg (s m).toFun (X.posPart_sub_negPart x)
            rw [(s m).map_add, (s m).map_neg] at this; exact this.symm
          have hn_eq : (s n).toFun x = (s n).toFun (X.posPart x) + -((s n).toFun (X.negPart x)) := by
            have := congrArg (s n).toFun (X.posPart_sub_negPart x)
            rw [(s n).map_add, (s n).map_neg] at this; exact this.symm
          rw [hm_eq, hn_eq, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.neg_add, Real.neg_add, Real.neg_neg]
          rw [Real.add_assoc ((s m).toFun (X.posPart x)),
              ← Real.add_assoc (-((s m).toFun (X.negPart x))),
              Real.add_comm (-((s m).toFun (X.negPart x))) (-((s n).toFun (X.posPart x))),
              Real.add_assoc (-((s n).toFun (X.posPart x))),
              ← Real.add_assoc ((s m).toFun (X.posPart x))]
        rw [hdiff]
        calc Real.abs (((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
              -((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)))
            ≤ Real.abs ((s m).toFun (X.posPart x) - (s n).toFun (X.posPart x)) +
              Real.abs ((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x)) := by
                rw [← Real.abs_neg ((s m).toFun (X.negPart x) - (s n).toFun (X.negPart x))]
                exact Real.abs_add _ _
          _ ≤ AMSpaceElem.amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n))) * φ.toFun (X.posPart x) +
              AMSpaceElem.amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n))) * φ.toFun (X.negPart x) :=
              Real.add_le_add hpos hneg
          _ = AMSpaceElem.amNorm (AMSpaceElem.add (s m) (AMSpaceElem.neg (s n))) * φ.toFun (X.abs x) := by
              rw [← Real.left_distrib, ← φ.map_add, X.posPart_add_negPart]
          _ ≤ (eps * Real.inv (φ.toFun (X.abs x))) * φ.toFun (X.abs x) :=
              Real.mul_le_mul_of_nonneg_right (hN m n hm hn) hfp.1
          _ = eps := by
              rw [Real.mul_assoc, Real.mul_comm (Real.inv (φ.toFun (X.abs x))),
                  Real.mul_inv_cancel hfx, Real.mul_one]
    let limFn : X.carrier → Real := fun x => Classical.choose (real_cauchy_converges (fun n => (s n).toFun x) (hp_cauchy x))
    have hlim : ∀ x eps, 0 < eps → ∃ N, ∀ n, N ≤ n → Real.abs ((s n).toFun x - limFn x) ≤ eps :=
      fun x => Classical.choose_spec (real_cauchy_converges (fun n => (s n).toFun x) (hp_cauchy x))
    have hlim_add : ∀ x y, limFn (X.add x y) = limFn x + limFn y := by
      intro x y
      have h0 : Real.abs (limFn (X.add x y) - (limFn x + limFn y)) ≤ 0 := by
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rw [Real.zero_add]
        have he3 : 0 < eps * Real.inv 3 := Real.mul_pos heps (Real.inv_pos (Real.ofNat_pos (n := 3) (by omega)))
        rcases hlim (X.add x y) (eps * Real.inv 3) he3 with ⟨N1, hN1⟩
        rcases hlim x (eps * Real.inv 3) he3 with ⟨N2, hN2⟩
        rcases hlim y (eps * Real.inv 3) he3 with ⟨N3, hN3⟩
        let N := Nat.max N1 (Nat.max N2 N3)
        have h1 := hN1 N (Nat.le_max_left _ _)
        have h2 := hN2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h3 := hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hdecomp : limFn (X.add x y) - (limFn x + limFn y) =
            -((s N).toFun (X.add x y) - limFn (X.add x y)) +
            (((s N).toFun x - limFn x) + ((s N).toFun y - limFn y)) := by
          rw [(s N).map_add, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.sub_eq_add_neg, Real.neg_add, Real.neg_add, Real.neg_neg]
          -- Cancel (s N x + s N y) with -(s N x) and -(s N y)
          have hl : -((s N).toFun x + (s N).toFun y) + limFn (X.add x y) +
              (((s N).toFun x + -limFn x) + ((s N).toFun y + -limFn y)) =
              limFn (X.add x y) + (-limFn x + -limFn y) := by
            have ha1 : ((s N).toFun x + -limFn x) + ((s N).toFun y + -limFn y) =
                ((s N).toFun x + (s N).toFun y) + (-limFn x + -limFn y) := by
              rw [Real.add_assoc ((s N).toFun x), ← Real.add_assoc (-limFn x),
                  Real.add_comm (-limFn x) ((s N).toFun y), Real.add_assoc ((s N).toFun y),
                  ← Real.add_assoc ((s N).toFun x)]
            rw [ha1, Real.add_comm (-((s N).toFun x + (s N).toFun y)) (limFn (X.add x y)),
                Real.add_assoc (limFn (X.add x y)), ← Real.add_assoc (-((s N).toFun x + (s N).toFun y)),
                Real.add_left_neg, Real.zero_add]
          exact hl.symm
        rw [hdecomp]
        have h3sum : eps * Real.inv 3 + (eps * Real.inv 3 + eps * Real.inv 3) = eps := by
          rw [← Real.left_distrib, ← Real.left_distrib]
          have h3eq : (3 : Real) = 1 + (1 + 1) := by
            apply Real.ext; intro q
            show q < 3 ↔ ∃ a bc, a < 1 ∧ (∃ b c, b < 1 ∧ c < 1 ∧ bc = b + c) ∧ q = a + bc
            have h3q : (3 : RatQ) = 1 + (1 + 1) := Quotient.sound (by show (3 : Int) * (1 * (1 * 1)) = (1 * (1 * 1) + (1 * 1 + 1 * 1) * 1) * 1; decide)
            constructor
            · intro hq
              have h3pos : (0 : RatQ) < 3 := (RatQ.lt_iff_ltPair ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩).mpr (by decide)
              let t := q * RatQ.inv 3
              have ht1 : t < 1 := by
                have := RatQ.mul_lt_mul_of_pos_right hq (RatQ.inv_pos h3pos)
                rwa [RatQ.mul_inv_cancel (Ne.symm h3pos.2)] at this
              have htsum : t + (t + t) = q := by
                rw [← RatQ.left_distrib, ← RatQ.left_distrib]
                have h1 : RatQ.inv 3 + (RatQ.inv 3 + RatQ.inv 3) = 1 := by
                  have : RatQ.inv 3 + (RatQ.inv 3 + RatQ.inv 3) = 3 * RatQ.inv 3 := by
                    rw [h3q, RatQ.right_distrib, RatQ.right_distrib, RatQ.one_mul]
                  rw [this, RatQ.mul_inv_cancel (Ne.symm h3pos.2)]
                rw [h1, RatQ.mul_one]
              exact ⟨t, t + t, ht1, ⟨t, t, ht1, ht1, rfl⟩, htsum.symm⟩
            · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
              rw [h3q]; exact RatQ.add_lt_add ha (RatQ.add_lt_add hb hc)
          have h3ne : (3 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (n := 3) (by omega)).2
          have h1 : Real.inv 3 + (Real.inv 3 + Real.inv 3) = 1 := by
            have : Real.inv 3 + (Real.inv 3 + Real.inv 3) = 3 * Real.inv 3 := by
              rw [h3eq, Real.right_distrib, Real.right_distrib, Real.one_mul]
            rw [this, Real.mul_inv_cancel h3ne]
          rw [h1, Real.mul_one]
        calc Real.abs (-((s N).toFun (X.add x y) - limFn (X.add x y)) +
              (((s N).toFun x - limFn x) + ((s N).toFun y - limFn y)))
            ≤ Real.abs (-((s N).toFun (X.add x y) - limFn (X.add x y))) +
              Real.abs (((s N).toFun x - limFn x) + ((s N).toFun y - limFn y)) := Real.abs_add _ _
          _ ≤ Real.abs ((s N).toFun (X.add x y) - limFn (X.add x y)) +
              (Real.abs ((s N).toFun x - limFn x) + Real.abs ((s N).toFun y - limFn y)) := by
                rw [Real.abs_neg]; exact Real.add_le_add_left (Real.abs_add _ _) _
          _ ≤ eps * Real.inv 3 + (eps * Real.inv 3 + eps * Real.inv 3) :=
              Real.add_le_add h1 (Real.add_le_add h2 h3)
          _ = eps := h3sum
      have h1 := Real.abs_le.mp h0; rw [Real.neg_zero] at h1
      have hdiff0 : limFn (X.add x y) - (limFn x + limFn y) = 0 := Real.le_antisymm h1.2 h1.1
      have := congrArg (· + (limFn x + limFn y)) hdiff0
      rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
    have hlim_smul : ∀ a x, limFn (X.smul a x) = a * limFn x := by
      intro a x
      have h0 : Real.abs (limFn (X.smul a x) - a * limFn x) ≤ 0 := by
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rw [Real.zero_add]
        have he2 : 0 < eps * Real.inv 2 := Real.half_pos heps
        have hden : 0 < Real.abs a + 1 :=
          Real.lt_of_le_of_lt (Real.abs_nonneg a) (by
            have := Real.add_lt_add_left Real.zero_lt_one (Real.abs a); rwa [Real.add_zero] at this)
        rcases hlim (X.smul a x) (eps * Real.inv 2) he2 with ⟨N1, hN1⟩
        rcases hlim x (eps * Real.inv 2 * Real.inv (Real.abs a + 1))
          (Real.mul_pos he2 (Real.inv_pos hden)) with ⟨N2, hN2⟩
        let N := Nat.max N1 N2
        have h1 := hN1 N (Nat.le_max_left _ _)
        have h2 := hN2 N (Nat.le_max_right _ _)
        have hdecomp : limFn (X.smul a x) - a * limFn x =
            -((s N).toFun (X.smul a x) - limFn (X.smul a x)) + a * ((s N).toFun x - limFn x) := by
          rw [(s N).map_smul, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.neg_add, Real.neg_neg, Real.left_distrib, Real.mul_neg,
              Real.add_comm (-(a * (s N).toFun x)) (limFn (X.smul a x)),
              Real.add_assoc (limFn (X.smul a x)), ← Real.add_assoc (-(a * (s N).toFun x)),
              Real.add_left_neg, Real.zero_add]
        rw [hdecomp]
        have h2' : Real.abs (a * ((s N).toFun x - limFn x)) ≤ eps * Real.inv 2 := by
          rw [Real.abs_mul]
          calc Real.abs a * Real.abs ((s N).toFun x - limFn x)
              ≤ (Real.abs a + 1) * (eps * Real.inv 2 * Real.inv (Real.abs a + 1)) :=
                Real.le_trans
                  (Real.mul_le_mul_of_nonneg_left h2 (Real.abs_nonneg a))
                  (Real.mul_le_mul_of_nonneg_right
                    (by have := Real.add_le_add_left Real.zero_lt_one.1 (Real.abs a); rwa [Real.add_zero] at this)
                    (Real.mul_pos he2 (Real.inv_pos hden)).1)
            _ = eps * Real.inv 2 := by
                rw [Real.mul_comm (Real.abs a + 1), Real.mul_assoc,
                    Real.mul_comm (Real.inv (Real.abs a + 1)),
                    Real.mul_inv_cancel (Ne.symm hden.2), Real.mul_one]
        calc Real.abs (-((s N).toFun (X.smul a x) - limFn (X.smul a x)) + a * ((s N).toFun x - limFn x))
            ≤ Real.abs (-((s N).toFun (X.smul a x) - limFn (X.smul a x))) +
              Real.abs (a * ((s N).toFun x - limFn x)) := Real.abs_add _ _
          _ ≤ eps * Real.inv 2 + eps * Real.inv 2 := by
                rw [Real.abs_neg]; exact Real.add_le_add h1 h2'
          _ = eps := Real.half_add_half eps
      have h1 := Real.abs_le.mp h0; rw [Real.neg_zero] at h1
      have hdiff0 : limFn (X.smul a x) - a * limFn x = 0 := Real.le_antisymm h1.2 h1.1
      have := congrArg (· + a * limFn x) hdiff0
      rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
    -- Boundedness of limFn and norm convergence
    rcases hs 1 Real.zero_lt_one with ⟨N0, hN0⟩
    let M : AMSpaceElem X φ := {
      toFun := limFn
      map_add := hlim_add
      map_smul := hlim_smul
      dom_bound := by
        refine ⟨AMSpaceElem.amNorm (s N0) + 1,
          by simpa [Real.add_zero] using Real.add_le_add (AMSpaceElem.amNorm_nonneg (s N0)) Real.zero_lt_one.1,
          fun x hx => ?_⟩
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rcases hlim x eps heps with ⟨N1, hN1⟩
        let n := Nat.max N0 N1
        have h1 := hN1 n (Nat.le_max_right _ _)
        have h2 := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s n) (AMSpaceElem.neg (s N0))) hx
        have h3 := AMSpaceElem.abs_le_amNorm (s N0) hx
        have h4 : Real.abs (limFn x) ≤ Real.abs ((s n).toFun x - limFn x) + Real.abs ((s n).toFun x) := by
          have heq : limFn x = -((s n).toFun x - limFn x) + (s n).toFun x := by
            rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg,
                Real.add_comm (-((s n).toFun x)), Real.add_assoc, Real.add_left_neg, Real.add_zero]
          have h := Real.abs_add (-((s n).toFun x - limFn x)) ((s n).toFun x)
          rw [← heq, Real.abs_neg] at h; exact h
        have h5 : Real.abs ((s n).toFun x) ≤ Real.abs ((s n).toFun x - (s N0).toFun x) + Real.abs ((s N0).toFun x) := by
          have heq : (s n).toFun x = ((s n).toFun x - (s N0).toFun x) + (s N0).toFun x := by
            rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero]
          have h := Real.abs_add ((s n).toFun x - (s N0).toFun x) ((s N0).toFun x)
          rwa [← heq] at h
        have h6 : Real.abs ((s n).toFun x - (s N0).toFun x) ≤ 1 * φ.toFun x :=
          Real.le_trans h2 (Real.mul_le_mul_of_nonneg_right (hN0 n N0 (Nat.le_max_left _ _) (Nat.le_refl N0)) (φ.map_nonneg hx))
        calc Real.abs (limFn x)
            ≤ eps + (1 * φ.toFun x + AMSpaceElem.amNorm (s N0) * φ.toFun x) :=
              Real.le_trans h4 (Real.add_le_add h1 (Real.le_trans h5 (Real.add_le_add h6 h3)))
          _ = (AMSpaceElem.amNorm (s N0) + 1) * φ.toFun x + eps := by
              rw [Real.right_distrib, Real.add_comm (1 * φ.toFun x), Real.add_comm eps]
    }
    refine ⟨M, fun eps heps => ?_⟩
    rcases hs eps heps with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    apply AMSpaceElem.amNorm_le _ heps.1
    intro x hx
    show Real.abs ((s n).toFun x + -limFn x) ≤ eps * φ.toFun x
    apply Real.le_of_forall_pos_le_add; intro delta hdelta
    rcases hlim x delta hdelta with ⟨N1, hN1⟩
    let m := Nat.max N N1
    have h1 := hN1 m (Nat.le_max_right _ _)
    have h2 := AMSpaceElem.abs_le_amNorm (AMSpaceElem.add (s n) (AMSpaceElem.neg (s m))) hx
    have h3 : Real.abs ((s n).toFun x - (s m).toFun x) ≤ eps * φ.toFun x :=
      Real.le_trans h2 (Real.mul_le_mul_of_nonneg_right (hN n m hn (Nat.le_max_left _ _)) (φ.map_nonneg hx))
    have hsplit : (s n).toFun x + -limFn x = ((s n).toFun x - (s m).toFun x) + ((s m).toFun x - limFn x) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc ((s n).toFun x),
          ← Real.add_assoc (-((s m).toFun x)), Real.add_left_neg, Real.zero_add]
    rw [hsplit]
    exact Real.le_trans (Real.abs_add _ _) (Real.add_le_add h3 h1)

end AMSpaceAndFreudenthal

-- ============================================================================
-- SECTION 7B: BAND PROJECTIONS AND FREUDENTHAL SPECTRAL APPROXIMATION IN M_φ
-- ============================================================================

section BandProjAndFreudenthal

universe u

theorem Real.ofNat_succ (k : Nat) : Real.ofNat (k + 1) = Real.ofNat k + 1 := by
  apply Real.ext; intro q
  show q < RatQ.ofNat (k + 1) ↔ ∃ a b, a < RatQ.ofNat k ∧ b < 1 ∧ q = a + b
  have hqeq : RatQ.ofNat (k + 1) = RatQ.ofNat k + 1 := Quotient.sound (by
    show (Int.ofNat (k + 1)) * (1 * 1) = (Int.ofNat k * 1 + 1 * 1) * 1
    have : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [this]; omega)
  constructor
  · intro hq
    rw [hqeq] at hq
    have hdiff : 0 < (RatQ.ofNat k + 1) + (-q) := by
      have := RatQ.add_lt_add_right hq (-q); rwa [RatQ.add_right_neg] at this
    let d := ((RatQ.ofNat k + 1) + (-q)) * RatQ.inv 2
    have hd : 0 < d := RatQ.mul_pos hdiff (RatQ.inv_pos RatQ.zero_lt_two)
    have hd2 : d + d = (RatQ.ofNat k + 1) + (-q) := by
      rw [← RatQ.left_distrib]
      have h1 : RatQ.inv 2 + RatQ.inv 2 = 1 := by
        have : RatQ.inv 2 + RatQ.inv 2 = 2 * RatQ.inv 2 := by
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
        rw [this, RatQ.mul_inv_cancel (Ne.symm RatQ.zero_lt_two.2)]
      rw [h1, RatQ.mul_one]
    refine ⟨RatQ.ofNat k + (-d), 1 + (-d), ?_, ?_, ?_⟩
    · have := RatQ.add_lt_add_left (RatQ.neg_lt_neg hd) (RatQ.ofNat k)
      simpa [RatQ.add_zero, show -(0 : RatQ) = 0 from rfl] using this
    · have := RatQ.add_lt_add_left (RatQ.neg_lt_neg hd) 1
      simpa [RatQ.add_zero, show -(0 : RatQ) = 0 from rfl] using this
    · have hsum : (RatQ.ofNat k + (-d)) + (1 + (-d)) = (RatQ.ofNat k + 1) + (-(d + d)) := by
        have hneg_add : -(d + d) = (-d) + (-d) := by
          have h1 : (d + d) + ((-d) + (-d)) = 0 := by
            rw [RatQ.add_assoc d, ← RatQ.add_assoc d (-d), RatQ.add_right_neg,
                RatQ.zero_add, RatQ.add_right_neg]
          have h2 := congrArg (-(d + d) + ·) h1
          rw [← RatQ.add_assoc, RatQ.add_left_neg, RatQ.zero_add, RatQ.add_zero] at h2
          exact h2.symm
        rw [hneg_add, RatQ.add_assoc (RatQ.ofNat k), ← RatQ.add_assoc (-d),
            RatQ.add_comm (-d) 1, RatQ.add_assoc 1, ← RatQ.add_assoc (RatQ.ofNat k)]
      rw [hsum, hd2]
      have h1 : ((RatQ.ofNat k + 1) + -q) + q = RatQ.ofNat k + 1 := by
        rw [RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
      have h2 := congrArg (· + -((RatQ.ofNat k + 1) + -q)) h1
      rw [RatQ.add_comm ((RatQ.ofNat k + 1) + -q) q, RatQ.add_assoc q,
          RatQ.add_right_neg, RatQ.add_zero] at h2
      exact h2
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [hqeq]; exact RatQ.add_lt_add ha hb

theorem Real.ofNat_add (a b : Nat) : Real.ofNat (a + b) = Real.ofNat a + Real.ofNat b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (Real.add_zero _).symm
  | succ k ih =>
    rw [← Nat.add_assoc, Real.ofNat_succ (a + k), ih, Real.ofNat_succ k, Real.add_assoc]

theorem BanachLattice.disjoint_inf_smul_nat (M : BanachLattice.{u}) {u v : M.carrier}
    (hu : M.le M.zero u) (hv : M.le M.zero v) (hdisj : M.inf u v = M.zero) (n : Nat) :
    M.inf u (M.smul (Real.ofNat n) v) = M.zero := by
  induction n with
  | zero =>
    change M.inf u (M.smul 0 v) = M.zero
    rw [M.toRealVecSpace.zero_smul]
    exact M.le_antisymm (M.inf_le_right _ _) (M.le_inf hu (M.le_refl M.zero))
  | succ k ih =>
    rw [Real.ofNat_succ, M.add_smul, M.one_smul]
    have hcomm : ∀ a b, M.inf a b = M.inf b a := fun a b =>
      M.le_antisymm (M.le_inf (M.inf_le_right _ _) (M.inf_le_left _ _))
                    (M.le_inf (M.inf_le_right _ _) (M.inf_le_left _ _))
    have hkn : (0 : Real) ≤ Real.ofNat k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Real.le_refl 0
      · exact (Real.ofNat_pos hk).1
    have hle : M.le (M.inf u (M.add (M.smul (Real.ofNat k) v) v)) M.zero := by
      rw [hcomm u]
      have h1 := M.inf_add_le (M.smul_nonneg hkn hv) hv hu
      rw [hcomm (M.smul (Real.ofNat k) v) u, hcomm v u, ih, hdisj, M.zero_add] at h1
      exact h1
    exact M.le_antisymm hle
      (M.le_inf hu (by have := M.add_le_add (M.smul_nonneg hkn hv) hv; rwa [M.zero_add] at this))

variable {X : BanachLattice.{u}} {φ : PosNormFunc X}

-- Band projection P_u on M = amSpaceBL X φ for u ≥ 0
noncomputable def bandProjPos (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m : AMSpaceElem X φ) : AMSpaceElem X φ :=
  AMSpaceElem.supSeq
    (fun n => (amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat n) u)) m
    (fun n => by
      have hle_u : (amSpaceBL X φ).le ((amSpaceBL X φ).smul (Real.ofNat n) u)
          ((amSpaceBL X φ).smul (Real.ofNat (n + 1)) u) := by
        rw [Real.ofNat_succ, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).one_smul]
        have := (amSpaceBL X φ).add_le_add_left hu ((amSpaceBL X φ).smul (Real.ofNat n) u)
        rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
      exact (amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
        ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) hle_u))
    (fun n => (amSpaceBL X φ).inf_le_left _ _)

theorem le_bandProjPos (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m : AMSpaceElem X φ) (n : Nat) :
    (amSpaceBL X φ).le ((amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat n) u))
      (bandProjPos u hu m) := by
  change AMSpaceElem.le _ (bandProjPos u hu m)
  unfold bandProjPos
  exact AMSpaceElem.le_supSeq (fun k => (amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat k) u)) m _ _ n

theorem bandProjPos_le (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m v : AMSpaceElem X φ)
    (hv : ∀ n : Nat, (amSpaceBL X φ).le ((amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat n) u)) v) :
    (amSpaceBL X φ).le (bandProjPos u hu m) v :=
  AMSpaceElem.supSeq_le _ _ _ _ hv

theorem bandProjPos_add (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {m1 m2 : AMSpaceElem X φ} (hm1 : AMSpaceElem.le AMSpaceElem.zero m1)
    (hm2 : AMSpaceElem.le AMSpaceElem.zero m2) :
    bandProjPos u hu (AMSpaceElem.add m1 m2) =
    AMSpaceElem.add (bandProjPos u hu m1) (bandProjPos u hu m2) := by
  apply (amSpaceBL X φ).le_antisymm
  · apply bandProjPos_le; intro n
    have hkn : (0 : Real) ≤ Real.ofNat n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Real.le_refl 0
      · exact (Real.ofNat_pos hn).1
    have h1 := (amSpaceBL X φ).inf_add_le hm1 hm2 ((amSpaceBL X φ).smul_nonneg hkn hu)
    exact (amSpaceBL X φ).le_trans h1
      ((amSpaceBL X φ).add_le_add (le_bandProjPos u hu m1 n) (le_bandProjPos u hu m2 n))
  · have h1 : ∀ n : Nat,
        (amSpaceBL X φ).le
          ((amSpaceBL X φ).add ((amSpaceBL X φ).inf m1 ((amSpaceBL X φ).smul (Real.ofNat n) u)) (bandProjPos u hu m2))
          (bandProjPos u hu ((amSpaceBL X φ).add m1 m2)) := by
      intro n
      have h2 : (amSpaceBL X φ).le (bandProjPos u hu m2)
          ((amSpaceBL X φ).add (bandProjPos u hu ((amSpaceBL X φ).add m1 m2))
            ((amSpaceBL X φ).neg ((amSpaceBL X φ).inf m1 ((amSpaceBL X φ).smul (Real.ofNat n) u)))) := by
        apply bandProjPos_le; intro k
        have hsum : (amSpaceBL X φ).le
            ((amSpaceBL X φ).add ((amSpaceBL X φ).inf m1 ((amSpaceBL X φ).smul (Real.ofNat n) u))
              ((amSpaceBL X φ).inf m2 ((amSpaceBL X φ).smul (Real.ofNat k) u)))
            ((amSpaceBL X φ).inf ((amSpaceBL X φ).add m1 m2) ((amSpaceBL X φ).smul (Real.ofNat (n + k)) u)) := by
          apply (amSpaceBL X φ).le_inf
          · exact (amSpaceBL X φ).add_le_add ((amSpaceBL X φ).inf_le_left _ _) ((amSpaceBL X φ).inf_le_left _ _)
          · rw [Real.ofNat_add, (amSpaceBL X φ).add_smul]
            exact (amSpaceBL X φ).add_le_add ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_right _ _)
        have hle := (amSpaceBL X φ).le_trans hsum (le_bandProjPos u hu ((amSpaceBL X φ).add m1 m2) (n + k))
        have hstep := (amSpaceBL X φ).add_le_add_right hle
          ((amSpaceBL X φ).neg ((amSpaceBL X φ).inf m1 ((amSpaceBL X φ).smul (Real.ofNat n) u)))
        rw [(amSpaceBL X φ).add_comm ((amSpaceBL X φ).inf m1 _), (amSpaceBL X φ).add_assoc,
            (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero] at hstep
        exact hstep
      have hstep := (amSpaceBL X φ).add_le_add_left h2
        ((amSpaceBL X φ).inf m1 ((amSpaceBL X φ).smul (Real.ofNat n) u))
      rw [(amSpaceBL X φ).add_comm (bandProjPos u hu ((amSpaceBL X φ).add m1 m2)),
          ← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).toRealVecSpace.add_right_neg,
          (amSpaceBL X φ).zero_add] at hstep
      exact hstep
    have h3 : (amSpaceBL X φ).le (bandProjPos u hu m1)
        ((amSpaceBL X φ).add (bandProjPos u hu ((amSpaceBL X φ).add m1 m2))
          ((amSpaceBL X φ).neg (bandProjPos u hu m2))) := by
      apply bandProjPos_le; intro n
      have hstep := (amSpaceBL X φ).add_le_add_right (h1 n) ((amSpaceBL X φ).neg (bandProjPos u hu m2))
      rw [(amSpaceBL X φ).add_assoc, (amSpaceBL X φ).toRealVecSpace.add_right_neg,
          (amSpaceBL X φ).toRealVecSpace.add_zero] at hstep
      exact hstep
    have hstep := (amSpaceBL X φ).add_le_add_right h3 (bandProjPos u hu m2)
    rw [(amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
        (amSpaceBL X φ).toRealVecSpace.add_zero] at hstep
    exact hstep

theorem bandProjPos_smul (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {a : Real} {m : AMSpaceElem X φ} (ha : 0 ≤ a) (_hm : AMSpaceElem.le AMSpaceElem.zero m) :
    bandProjPos u hu (AMSpaceElem.smul a m) = AMSpaceElem.smul a (bandProjPos u hu m) := by
  by_cases ha0 : a = 0
  · subst ha0
    change bandProjPos u hu ((amSpaceBL X φ).smul 0 m) = (amSpaceBL X φ).smul 0 (bandProjPos u hu m)
    rw [(amSpaceBL X φ).toRealVecSpace.zero_smul, (amSpaceBL X φ).toRealVecSpace.zero_smul]
    apply (amSpaceBL X φ).le_antisymm
    · apply bandProjPos_le; intro n; exact (amSpaceBL X φ).inf_le_left _ _
    · have h0 := le_bandProjPos u hu (amSpaceBL X φ).zero 0
      have h0eq : (amSpaceBL X φ).inf (amSpaceBL X φ).zero ((amSpaceBL X φ).smul (Real.ofNat 0) u) =
          (amSpaceBL X φ).zero :=
        (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) (by
            change (amSpaceBL X φ).le (amSpaceBL X φ).zero ((amSpaceBL X φ).smul 0 u)
            rw [(amSpaceBL X φ).toRealVecSpace.zero_smul]; exact (amSpaceBL X φ).le_refl _))
      rwa [h0eq] at h0
  · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
    have hinv : 0 < Real.inv a := Real.inv_pos hap
    have hsmul_inf : ∀ {c : Real} (hc : 0 ≤ c) (x y : (amSpaceBL X φ).carrier),
        (amSpaceBL X φ).smul c ((amSpaceBL X φ).inf x y) =
        (amSpaceBL X φ).inf ((amSpaceBL X φ).smul c x) ((amSpaceBL X φ).smul c y) := fun {c} hc x y => by
      unfold BanachLattice.inf
      rw [(amSpaceBL X φ).toRealVecSpace.smul_neg, (amSpaceBL X φ).smul_sup hc,
          (amSpaceBL X φ).toRealVecSpace.smul_neg, (amSpaceBL X φ).toRealVecSpace.smul_neg]
    apply (amSpaceBL X φ).le_antisymm
    · apply bandProjPos_le; intro n
      rcases Real.exists_nat_gt (Real.inv a * Real.ofNat n) with ⟨k, hk⟩
      have hle1 : (amSpaceBL X φ).le ((amSpaceBL X φ).smul (Real.ofNat n) u)
          ((amSpaceBL X φ).smul a ((amSpaceBL X φ).smul (Real.ofNat k) u)) := by
        rw [← (amSpaceBL X φ).mul_smul]
        have hscal : Real.ofNat n ≤ a * Real.ofNat k := by
          have := Real.mul_le_mul_of_nonneg_left hk.1 ha
          rwa [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul] at this
        have hdiff : 0 ≤ a * Real.ofNat k - Real.ofNat n := by
          have := Real.add_le_add_right hscal (-Real.ofNat n); rwa [Real.add_right_neg] at this
        have h2 := (amSpaceBL X φ).smul_nonneg hdiff hu
        rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h2
        have := (amSpaceBL X φ).add_le_add_right h2 ((amSpaceBL X φ).smul (Real.ofNat n) u)
        rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
             (amSpaceBL X φ).toRealVecSpace.add_zero] at this
      have hle2 : (amSpaceBL X φ).le
          ((amSpaceBL X φ).inf ((amSpaceBL X φ).smul a m) ((amSpaceBL X φ).smul (Real.ofNat n) u))
          ((amSpaceBL X φ).smul a ((amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat k) u))) := by
        rw [hsmul_inf ha]
        exact (amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
          ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) hle1)
      exact (amSpaceBL X φ).le_trans hle2 ((amSpaceBL X φ).smul_le_smul_of_nonneg ha (le_bandProjPos u hu m k))
    · have h1 : (amSpaceBL X φ).le (bandProjPos u hu m)
          ((amSpaceBL X φ).smul (Real.inv a) (bandProjPos u hu ((amSpaceBL X φ).smul a m))) := by
        apply bandProjPos_le; intro n
        rcases Real.exists_nat_gt (a * Real.ofNat n) with ⟨k, hk⟩
        have hle1 : (amSpaceBL X φ).le ((amSpaceBL X φ).smul (a * Real.ofNat n) u)
            ((amSpaceBL X φ).smul (Real.ofNat k) u) := by
          have hdiff : 0 ≤ Real.ofNat k - a * Real.ofNat n := by
            have := Real.add_le_add_right hk.1 (-(a * Real.ofNat n)); rwa [Real.add_right_neg] at this
          have h2 := (amSpaceBL X φ).smul_nonneg hdiff hu
          rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h2
          have := (amSpaceBL X φ).add_le_add_right h2 ((amSpaceBL X φ).smul (a * Real.ofNat n) u)
          rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
               (amSpaceBL X φ).toRealVecSpace.add_zero] at this
        have hle2 : (amSpaceBL X φ).le
            ((amSpaceBL X φ).smul a ((amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat n) u)))
            ((amSpaceBL X φ).inf ((amSpaceBL X φ).smul a m) ((amSpaceBL X φ).smul (Real.ofNat k) u)) := by
          rw [hsmul_inf ha, ← (amSpaceBL X φ).mul_smul]
          exact (amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
            ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) hle1)
        have h3 := (amSpaceBL X φ).smul_le_smul_of_nonneg hinv.1
          ((amSpaceBL X φ).le_trans hle2 (le_bandProjPos u hu ((amSpaceBL X φ).smul a m) k))
        rwa [← (amSpaceBL X φ).mul_smul, Real.mul_comm (Real.inv a) a,
             Real.mul_inv_cancel ha0, (amSpaceBL X φ).one_smul] at h3
      have h2 := (amSpaceBL X φ).smul_le_smul_of_nonneg ha h1
      rwa [← (amSpaceBL X φ).mul_smul, Real.mul_inv_cancel ha0, (amSpaceBL X φ).one_smul] at h2

-- Linear band projection P_u on all of M_φ
noncomputable def bandProj (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m : AMSpaceElem X φ) : AMSpaceElem X φ :=
  (amSpaceBL X φ).add
    (bandProjPos u hu ((amSpaceBL X φ).posPart m))
    ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m)))

theorem bandProj_of_nonneg (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {m : AMSpaceElem X φ} (hm : AMSpaceElem.le AMSpaceElem.zero m) :
    bandProj u hu m = bandProjPos u hu m := by
  have hpos : (amSpaceBL X φ).posPart m = m :=
    (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) hm) ((amSpaceBL X φ).le_sup_left _ _)
  have hneg : (amSpaceBL X φ).negPart m = (amSpaceBL X φ).zero :=
    (amSpaceBL X φ).le_antisymm
      ((amSpaceBL X φ).sup_le (by have := (amSpaceBL X φ).neg_le_neg hm; rwa [(amSpaceBL X φ).neg_zero] at this) ((amSpaceBL X φ).le_refl _))
      ((amSpaceBL X φ).le_sup_right _ _)
  have h0 : bandProjPos u hu (amSpaceBL X φ).zero = (amSpaceBL X φ).zero := by
    have := bandProjPos_smul u hu (Real.le_refl 0) ((amSpaceBL X φ).le_refl (amSpaceBL X φ).zero)
    change bandProjPos u hu ((amSpaceBL X φ).smul 0 (amSpaceBL X φ).zero) =
      (amSpaceBL X φ).smul 0 (bandProjPos u hu (amSpaceBL X φ).zero) at this
    rwa [(amSpaceBL X φ).toRealVecSpace.zero_smul, (amSpaceBL X φ).toRealVecSpace.zero_smul] at this
  unfold bandProj
  rw [hpos, hneg, h0, (amSpaceBL X φ).neg_zero, (amSpaceBL X φ).toRealVecSpace.add_zero]

theorem bandProj_add (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m1 m2 : AMSpaceElem X φ) :
    bandProj u hu (AMSpaceElem.add m1 m2) = AMSpaceElem.add (bandProj u hu m1) (bandProj u hu m2) := by
  have hp0 : ∀ z : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart z) :=
    fun z => (amSpaceBL X φ).le_sup_right z (amSpaceBL X φ).zero
  have hn0 : ∀ z : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart z) :=
    fun z => (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg z) (amSpaceBL X φ).zero
  have hdiff : ∀ {a b : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero a → AMSpaceElem.le AMSpaceElem.zero b →
      bandProj u hu ((amSpaceBL X φ).add a ((amSpaceBL X φ).neg b)) =
      (amSpaceBL X φ).add (bandProjPos u hu a) ((amSpaceBL X φ).neg (bandProjPos u hu b)) := by
    intro a b ha hb
    let m := (amSpaceBL X φ).add a ((amSpaceBL X φ).neg b)
    have h1 : (amSpaceBL X φ).add ((amSpaceBL X φ).posPart m) b =
        (amSpaceBL X φ).add a ((amSpaceBL X φ).negPart m) := by
      have h2 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).add w ((amSpaceBL X φ).negPart m)) b)
        ((amSpaceBL X φ).posPart_sub_negPart m)
      have hl : (amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).posPart m)
          ((amSpaceBL X φ).neg ((amSpaceBL X φ).negPart m))) ((amSpaceBL X φ).negPart m)) b =
          (amSpaceBL X φ).add ((amSpaceBL X φ).posPart m) b := by
        rw [(amSpaceBL X φ).add_assoc ((amSpaceBL X φ).posPart m), (amSpaceBL X φ).add_left_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero]
      have hr : (amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).add a ((amSpaceBL X φ).neg b))
          ((amSpaceBL X φ).negPart m)) b = (amSpaceBL X φ).add a ((amSpaceBL X φ).negPart m) := by
        rw [(amSpaceBL X φ).add_assoc ((amSpaceBL X φ).add a ((amSpaceBL X φ).neg b)),
            (amSpaceBL X φ).add_comm ((amSpaceBL X φ).negPart m) b,
            ← (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).add a ((amSpaceBL X φ).neg b)),
            (amSpaceBL X φ).add_assoc a, (amSpaceBL X φ).add_left_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero]
      rw [hl, hr] at h2; exact h2
    have h3 : (amSpaceBL X φ).add (bandProjPos u hu ((amSpaceBL X φ).posPart m)) (bandProjPos u hu b) =
        (amSpaceBL X φ).add (bandProjPos u hu a) (bandProjPos u hu ((amSpaceBL X φ).negPart m)) := by
      change AMSpaceElem.add _ _ = AMSpaceElem.add _ _
      rw [← bandProjPos_add u hu (hp0 m) hb]
      change bandProjPos u hu ((amSpaceBL X φ).add ((amSpaceBL X φ).posPart m) b) = _
      rw [h1]
      exact bandProjPos_add u hu ha (hn0 m)
    have h4 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).add w
        ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m))))
        ((amSpaceBL X φ).neg (bandProjPos u hu b))) h3
    have hl : (amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).add
        (bandProjPos u hu ((amSpaceBL X φ).posPart m)) (bandProjPos u hu b))
        ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m))))
        ((amSpaceBL X φ).neg (bandProjPos u hu b)) = bandProj u hu m := by
      rw [(amSpaceBL X φ).add_assoc (bandProjPos u hu ((amSpaceBL X φ).posPart m)),
          (amSpaceBL X φ).add_comm (bandProjPos u hu b) ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m))),
          ← (amSpaceBL X φ).add_assoc (bandProjPos u hu ((amSpaceBL X φ).posPart m)),
          (amSpaceBL X φ).add_assoc _ (bandProjPos u hu b),
          (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero]
      rfl
    have hr : (amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).add
        (bandProjPos u hu a) (bandProjPos u hu ((amSpaceBL X φ).negPart m)))
        ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m))))
        ((amSpaceBL X φ).neg (bandProjPos u hu b)) =
        (amSpaceBL X φ).add (bandProjPos u hu a) ((amSpaceBL X φ).neg (bandProjPos u hu b)) := by
      rw [(amSpaceBL X φ).add_assoc (bandProjPos u hu a),
          (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero]
    rw [hl, hr] at h4; exact h4
  have hm12 : (amSpaceBL X φ).add m1 m2 =
      (amSpaceBL X φ).add ((amSpaceBL X φ).add ((amSpaceBL X φ).posPart m1) ((amSpaceBL X φ).posPart m2))
        ((amSpaceBL X φ).neg ((amSpaceBL X φ).add ((amSpaceBL X φ).negPart m1) ((amSpaceBL X φ).negPart m2))) := by
    rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).posPart m1),
        ← (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).posPart m2),
        (amSpaceBL X φ).add_comm ((amSpaceBL X φ).posPart m2) ((amSpaceBL X φ).neg ((amSpaceBL X φ).negPart m1)),
        (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).neg ((amSpaceBL X φ).negPart m1)),
        ← (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).posPart m1),
        (amSpaceBL X φ).posPart_sub_negPart, (amSpaceBL X φ).posPart_sub_negPart]
  change bandProj u hu ((amSpaceBL X φ).add m1 m2) = (amSpaceBL X φ).add (bandProj u hu m1) (bandProj u hu m2)
  rw [hm12, hdiff
    (by have := (amSpaceBL X φ).add_le_add (hp0 m1) (hp0 m2); rwa [(amSpaceBL X φ).zero_add] at this)
    (by have := (amSpaceBL X φ).add_le_add (hn0 m1) (hn0 m2); rwa [(amSpaceBL X φ).zero_add] at this)]
  have ha1 := bandProjPos_add u hu (hp0 m1) (hp0 m2)
  have ha2 := bandProjPos_add u hu (hn0 m1) (hn0 m2)
  change (amSpaceBL X φ).add (bandProjPos u hu (AMSpaceElem.add _ _))
    ((amSpaceBL X φ).neg (bandProjPos u hu (AMSpaceElem.add _ _))) = _
  rw [ha1, ha2]
  change (amSpaceBL X φ).add ((amSpaceBL X φ).add _ _) ((amSpaceBL X φ).neg ((amSpaceBL X φ).add _ _)) = _
  rw [(amSpaceBL X φ).neg_add]
  unfold bandProj
  rw [(amSpaceBL X φ).add_assoc (bandProjPos u hu ((amSpaceBL X φ).posPart m1)),
      ← (amSpaceBL X φ).add_assoc (bandProjPos u hu ((amSpaceBL X φ).posPart m2)),
      (amSpaceBL X φ).add_comm (bandProjPos u hu ((amSpaceBL X φ).posPart m2))
        ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m1))),
      (amSpaceBL X φ).add_assoc ((amSpaceBL X φ).neg (bandProjPos u hu ((amSpaceBL X φ).negPart m1))),
      ← (amSpaceBL X φ).add_assoc (bandProjPos u hu ((amSpaceBL X φ).posPart m1))]

theorem bandProj_smul (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (a : Real) (m : AMSpaceElem X φ) :
    bandProj u hu (AMSpaceElem.smul a m) = AMSpaceElem.smul a (bandProj u hu m) := by
  have hp0 : ∀ z : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart z) :=
    fun z => (amSpaceBL X φ).le_sup_right z (amSpaceBL X φ).zero
  have hn0 : ∀ z : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart z) :=
    fun z => (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg z) (amSpaceBL X φ).zero
  have hneg : ∀ z, bandProj u hu ((amSpaceBL X φ).neg z) = (amSpaceBL X φ).neg (bandProj u hu z) := fun z => by
    have h1 : (amSpaceBL X φ).add (bandProj u hu z) (bandProj u hu ((amSpaceBL X φ).neg z)) = (amSpaceBL X φ).zero := by
      change AMSpaceElem.add _ _ = _
      rw [← bandProj_add u hu]
      change bandProj u hu ((amSpaceBL X φ).add z ((amSpaceBL X φ).neg z)) = _
      rw [(amSpaceBL X φ).toRealVecSpace.add_right_neg,
          bandProj_of_nonneg u hu ((amSpaceBL X φ).le_refl (amSpaceBL X φ).zero)]
      have := bandProjPos_smul u hu (Real.le_refl 0) ((amSpaceBL X φ).le_refl (amSpaceBL X φ).zero)
      change bandProjPos u hu ((amSpaceBL X φ).smul 0 (amSpaceBL X φ).zero) =
        (amSpaceBL X φ).smul 0 (bandProjPos u hu (amSpaceBL X φ).zero) at this
      rwa [(amSpaceBL X φ).toRealVecSpace.zero_smul, (amSpaceBL X φ).toRealVecSpace.zero_smul] at this
    have h2 := congrArg ((amSpaceBL X φ).add ((amSpaceBL X φ).neg (bandProj u hu z))) h1
    rw [← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).zero_add,
        (amSpaceBL X φ).toRealVecSpace.add_zero] at h2
    exact h2
  have hpos_smul : ∀ {c : Real} (hc : 0 ≤ c) (z : AMSpaceElem X φ),
      bandProj u hu ((amSpaceBL X φ).smul c z) = (amSpaceBL X φ).smul c (bandProj u hu z) := fun {c} hc z => by
    have hz := (amSpaceBL X φ).posPart_sub_negPart z
    have hcz : (amSpaceBL X φ).smul c z =
        (amSpaceBL X φ).add ((amSpaceBL X φ).smul c ((amSpaceBL X φ).posPart z))
          ((amSpaceBL X φ).neg ((amSpaceBL X φ).smul c ((amSpaceBL X φ).negPart z))) := by
      rw [← (amSpaceBL X φ).toRealVecSpace.smul_neg, ← (amSpaceBL X φ).smul_add, hz]
    rw [hcz]
    change bandProj u hu (AMSpaceElem.add _ _) = _
    rw [bandProj_add]
    change (amSpaceBL X φ).add _ (bandProj u hu ((amSpaceBL X φ).neg _)) = _
    rw [hneg,
        bandProj_of_nonneg u hu ((amSpaceBL X φ).smul_nonneg hc (hp0 z)),
        bandProj_of_nonneg u hu ((amSpaceBL X φ).smul_nonneg hc (hn0 z))]
    change (amSpaceBL X φ).add (bandProjPos u hu (AMSpaceElem.smul c _))
      ((amSpaceBL X φ).neg (bandProjPos u hu (AMSpaceElem.smul c _))) = _
    rw [bandProjPos_smul u hu hc (hp0 z), bandProjPos_smul u hu hc (hn0 z)]
    change (amSpaceBL X φ).add ((amSpaceBL X φ).smul c _) ((amSpaceBL X φ).neg ((amSpaceBL X φ).smul c _)) = _
    rw [← (amSpaceBL X φ).toRealVecSpace.smul_neg, ← (amSpaceBL X φ).smul_add]
    rfl
  by_cases ha : 0 ≤ a
  · exact hpos_smul ha m
  · have ha' : a < 0 := (Real.lt_or_ge a 0).resolve_right ha
    have hna : 0 ≤ -a := by have := Real.neg_le_neg ha'.1; rwa [Real.neg_zero] at this
    change bandProj u hu ((amSpaceBL X φ).smul a m) = (amSpaceBL X φ).smul a (bandProj u hu m)
    have h1 : (amSpaceBL X φ).smul a m = (amSpaceBL X φ).neg ((amSpaceBL X φ).smul (-a) m) := by
      rw [(amSpaceBL X φ).toRealVecSpace.neg_smul, (amSpaceBL X φ).neg_neg]
    rw [h1, hneg, hpos_smul hna, ← (amSpaceBL X φ).toRealVecSpace.neg_smul, Real.neg_neg]

theorem bandProj_nonneg (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {m : AMSpaceElem X φ} (hm : AMSpaceElem.le AMSpaceElem.zero m) :
    AMSpaceElem.le AMSpaceElem.zero (bandProj u hu m) := by
  rw [bandProj_of_nonneg u hu hm]
  have h0 := le_bandProjPos u hu m 0
  have h00 : (amSpaceBL X φ).le (amSpaceBL X φ).zero
      ((amSpaceBL X φ).inf m ((amSpaceBL X φ).smul (Real.ofNat 0) u)) :=
    (amSpaceBL X φ).le_inf hm (by
      change (amSpaceBL X φ).le (amSpaceBL X φ).zero ((amSpaceBL X φ).smul 0 u)
      rw [(amSpaceBL X φ).toRealVecSpace.zero_smul]; exact (amSpaceBL X φ).le_refl _)
  exact (amSpaceBL X φ).le_trans h00 h0

theorem bandProj_le_self (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {m : AMSpaceElem X φ} (hm : AMSpaceElem.le AMSpaceElem.zero m) :
    AMSpaceElem.le (bandProj u hu m) m := by
  rw [bandProj_of_nonneg u hu hm]
  apply bandProjPos_le; intro n
  exact (amSpaceBL X φ).inf_le_left _ _

theorem bandProj_mono (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {m1 m2 : AMSpaceElem X φ} (h : AMSpaceElem.le m1 m2) :
    AMSpaceElem.le (bandProj u hu m1) (bandProj u hu m2) := by
  have hdiff : (amSpaceBL X φ).le (amSpaceBL X φ).zero ((amSpaceBL X φ).add m2 ((amSpaceBL X φ).neg m1)) := by
    have := (amSpaceBL X φ).add_le_add_right h ((amSpaceBL X φ).neg m1)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have h1 := bandProj_nonneg u hu hdiff
  change AMSpaceElem.le AMSpaceElem.zero (bandProj u hu (AMSpaceElem.add m2 (AMSpaceElem.neg m1))) at h1
  rw [bandProj_add] at h1
  have hneg : bandProj u hu (AMSpaceElem.neg m1) = AMSpaceElem.neg (bandProj u hu m1) := by
    have hsm : AMSpaceElem.neg m1 = AMSpaceElem.smul (-1) m1 := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m1
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  rw [hneg] at h1
  have h2 := (amSpaceBL X φ).add_le_add_right h1 (bandProj u hu m1)
  rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
       (amSpaceBL X φ).toRealVecSpace.add_zero] at h2

theorem bandProj_self (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u) :
    bandProj u hu u = u := by
  apply (amSpaceBL X φ).le_antisymm (bandProj_le_self u hu hu)
  rw [bandProj_of_nonneg u hu hu]
  have h1 := le_bandProjPos u hu u 1
  have h1eq : (amSpaceBL X φ).inf u ((amSpaceBL X φ).smul (Real.ofNat 1) u) = u := by
    change (amSpaceBL X φ).inf u ((amSpaceBL X φ).smul 1 u) = u
    rw [(amSpaceBL X φ).one_smul]
    exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
      ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_refl _))
  rwa [h1eq] at h1

theorem bandProj_of_disjoint (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    {v : AMSpaceElem X φ} (hv : AMSpaceElem.le AMSpaceElem.zero v)
    (hdisj : (amSpaceBL X φ).inf u v = AMSpaceElem.zero) :
    bandProj u hu v = AMSpaceElem.zero := by
  apply (amSpaceBL X φ).le_antisymm _ (bandProj_nonneg u hu hv)
  rw [bandProj_of_nonneg u hu hv]
  apply bandProjPos_le; intro n
  have hcomm2 : (amSpaceBL X φ).inf v u = (amSpaceBL X φ).zero := by
    have : (amSpaceBL X φ).inf v u = (amSpaceBL X φ).inf u v :=
      (amSpaceBL X φ).le_antisymm
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
    rw [this]; exact hdisj
  rw [BanachLattice.disjoint_inf_smul_nat (amSpaceBL X φ) hv hu hcomm2 n]
  exact (amSpaceBL X φ).le_refl _

-- Components of the strong unit e = AMSpaceElem.unit
def IsComp (c : AMSpaceElem X φ) : Prop :=
  AMSpaceElem.le AMSpaceElem.zero c ∧
  AMSpaceElem.le c AMSpaceElem.unit ∧
  (amSpaceBL X φ).inf c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) = AMSpaceElem.zero

theorem bandProj_idem (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (m : AMSpaceElem X φ) :
    bandProj u hu (bandProj u hu m) = bandProj u hu m := by
  have hpos : ∀ {z : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero z →
      bandProj u hu (bandProj u hu z) = bandProj u hu z := by
    intro z hz
    apply (amSpaceBL X φ).le_antisymm
    · exact bandProj_le_self u hu (bandProj_nonneg u hu hz)
    · rw [bandProj_of_nonneg u hu hz]
      apply bandProjPos_le; intro n
      have hkn : (0 : Real) ≤ Real.ofNat n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Real.le_refl 0
        · exact (Real.ofNat_pos hn).1
      have hle_nu : AMSpaceElem.le ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u))
          ((amSpaceBL X φ).smul (Real.ofNat n) u) := (amSpaceBL X φ).inf_le_right _ _
      have h0_w : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u)) :=
        (amSpaceBL X φ).le_inf hz ((amSpaceBL X φ).smul_nonneg hkn hu)
      have hfix : bandProj u hu ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u)) =
          (amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u) := by
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self u hu h0_w)
        rw [bandProj_of_nonneg u hu h0_w]
        have hstep := le_bandProjPos u hu ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u)) n
        have heq : (amSpaceBL X φ).inf ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u))
            ((amSpaceBL X φ).smul (Real.ofNat n) u) =
            (amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u) :=
          (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) hle_nu)
        rwa [heq] at hstep
      have hle_z : AMSpaceElem.le ((amSpaceBL X φ).inf z ((amSpaceBL X φ).smul (Real.ofNat n) u))
          (bandProj u hu z) := by
        rw [bandProj_of_nonneg u hu hz]; exact le_bandProjPos u hu z n
      rw [← bandProj_of_nonneg u hu hz, ← hfix]
      exact bandProj_mono u hu hle_z
  have hm := (amSpaceBL X φ).posPart_sub_negPart m
  have hp0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m) :=
    (amSpaceBL X φ).le_sup_right m AMSpaceElem.zero
  have hn0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m) :=
    (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg m) AMSpaceElem.zero
  have hneg : ∀ z, bandProj u hu (AMSpaceElem.neg z) = AMSpaceElem.neg (bandProj u hu z) := fun z => by
    have hsm : AMSpaceElem.neg z = AMSpaceElem.smul (-1) z := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul z
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have h1 := congrArg (fun w => bandProj u hu (bandProj u hu w)) hm
  have h2 := congrArg (bandProj u hu) hm
  rw [← h1, ← h2]
  change bandProj u hu (bandProj u hu (AMSpaceElem.add _ (AMSpaceElem.neg _))) =
         bandProj u hu (AMSpaceElem.add _ (AMSpaceElem.neg _))
  rw [bandProj_add, hneg, bandProj_add, hneg, hpos hp0, hpos hn0]

theorem bandProj_unit_isComp (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u) :
    IsComp (bandProj u hu AMSpaceElem.unit) := by
  have he0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.unit (X := X) (φ := φ)) :=
    fun x hx => φ.map_nonneg hx
  let c := bandProj u hu AMSpaceElem.unit
  refine ⟨bandProj_nonneg u hu he0, bandProj_le_self u hu he0, ?_⟩
  have hdiff0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) := by
    have := (amSpaceBL X φ).add_le_add_right (bandProj_le_self u hu he0) ((amSpaceBL X φ).neg c)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have hinf0 : AMSpaceElem.le AMSpaceElem.zero
      ((amSpaceBL X φ).inf c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c))) :=
    (amSpaceBL X φ).le_inf (bandProj_nonneg u hu he0) hdiff0
  -- P_u(e - c) = c - c = 0, so P_u(c ∧ (e - c)) = 0, while c ∧ (e - c) ≤ c ⇒ P_u(c ∧ (e - c)) = c ∧ (e - c)!
  have hp_compl : bandProj u hu ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) = AMSpaceElem.zero := by
    have hneg : bandProj u hu (AMSpaceElem.neg c) = AMSpaceElem.neg (bandProj u hu c) := by
      have hsm : AMSpaceElem.neg c = AMSpaceElem.smul (-1) c := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul c
      rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
    change bandProj u hu (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)) = AMSpaceElem.zero
    rw [bandProj_add, hneg, bandProj_idem]
    exact (amSpaceBL X φ).toRealVecSpace.add_right_neg c
  have hfix : ∀ {w : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero w →
      AMSpaceElem.le w c → bandProj u hu w = w := by
    intro w hw0 hwc
    -- c - w ≥ 0, P_u(w) + P_u(c - w) = P_u(c) = c = w + (c - w), and P_u(w) ≤ w, P_u(c - w) ≤ c - w!
    have hcw0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).add c ((amSpaceBL X φ).neg w)) := by
      have := (amSpaceBL X φ).add_le_add_right hwc ((amSpaceBL X φ).neg w)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hsum : (amSpaceBL X φ).add (bandProj u hu w) (bandProj u hu ((amSpaceBL X φ).add c ((amSpaceBL X φ).neg w))) = c := by
      change AMSpaceElem.add _ _ = c
      rw [← bandProj_add]
      have hcw : AMSpaceElem.add w ((amSpaceBL X φ).add c ((amSpaceBL X φ).neg w)) = c := by
        change (amSpaceBL X φ).add w ((amSpaceBL X φ).add c ((amSpaceBL X φ).neg w)) = c
        rw [(amSpaceBL X φ).add_comm w, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero]
      rw [hcw]; exact bandProj_idem u hu AMSpaceElem.unit
    apply (amSpaceBL X φ).le_antisymm (bandProj_le_self u hu hw0)
    have hle := (amSpaceBL X φ).add_le_add_left (bandProj_le_self u hu hcw0) (bandProj u hu w)
    rw [hsum] at hle
    have := (amSpaceBL X φ).add_le_add_right hle ((amSpaceBL X φ).neg ((amSpaceBL X φ).add c ((amSpaceBL X φ).neg w)))
    rw [(amSpaceBL X φ).add_assoc (bandProj u hu w), (amSpaceBL X φ).toRealVecSpace.add_right_neg,
        (amSpaceBL X φ).toRealVecSpace.add_zero, (amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg,
        ← (amSpaceBL X φ).add_assoc c, (amSpaceBL X φ).toRealVecSpace.add_right_neg,
        (amSpaceBL X φ).zero_add] at this
    exact this
  have h1 := hfix hinf0 ((amSpaceBL X φ).inf_le_left _ _)
  have h2 : AMSpaceElem.le (bandProj u hu ((amSpaceBL X φ).inf c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c))))
      AMSpaceElem.zero := by
    rw [← hp_compl]; exact bandProj_mono u hu ((amSpaceBL X φ).inf_le_right _ _)
  rw [h1] at h2
  exact (amSpaceBL X φ).le_antisymm h2 hinf0

theorem bandProj_comp_eq (c : AMSpaceElem X φ) (hc : IsComp c) :
    bandProj c hc.1 AMSpaceElem.unit = c := by
  have he0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.unit (X := X) (φ := φ)) :=
    fun x hx => φ.map_nonneg hx
  have hdiff0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) := by
    have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have hdecomp : AMSpaceElem.unit = AMSpaceElem.add c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) := by
    have h1 : (amSpaceBL X φ).add c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) = AMSpaceElem.unit := by
      rw [(amSpaceBL X φ).add_comm c, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
          (amSpaceBL X φ).toRealVecSpace.add_zero]
    exact h1.symm
  have hstep := congrArg (bandProj c hc.1) hdecomp
  rw [hstep, bandProj_add, bandProj_self, bandProj_of_disjoint c hc.1 hdiff0 hc.2.2]
  exact (amSpaceBL X φ).toRealVecSpace.add_zero c

theorem bandProj_eq_of_unit_eq (u1 u2 : AMSpaceElem X φ)
    (hu1 : AMSpaceElem.le AMSpaceElem.zero u1) (hu2 : AMSpaceElem.le AMSpaceElem.zero u2)
    (heq : bandProj u1 hu1 AMSpaceElem.unit = bandProj u2 hu2 AMSpaceElem.unit)
    (m : AMSpaceElem X φ) :
    bandProj u1 hu1 m = bandProj u2 hu2 m := by
  -- For 0 ≤ m ≤ C • e, P_{u1}(m) + P_{u1}(C e - m) = C c = P_{u2}(m) + P_{u2}(C e - m)!
  -- Even simpler: show for 0 ≤ m, if m ≤ C e then P_{u1}(m) = P_{c}(m) where c = P_{u1}(e)!
  -- Because 0 ≤ m ∧ n u1 ≤ C e ∧ n u1 = C (e ∧ (n/C) u1) ≤ C c, so P_{u1}(m) ≤ C c ⇒ P_{c}(P_{u1}(m)) = P_{u1}(m)!
  -- And similarly P_{u1}(m - P_c(m)) ≤ P_{u1}(C (e - c)) = 0!
  have hpc : ∀ (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u) (z : AMSpaceElem X φ),
      bandProj u hu z = bandProj (bandProj u hu AMSpaceElem.unit) (bandProj_unit_isComp u hu).1 z := by
    intro u hu z
    let c := bandProj u hu AMSpaceElem.unit
    have hc := bandProj_unit_isComp u hu
    have hdiff0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) := by
      have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hpos : ∀ {w : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero w →
        bandProj u hu w = bandProj c hc.1 w := by
      intro w hw0
      let C := AMSpaceElem.amNorm w
      have hC0 : 0 ≤ C := AMSpaceElem.amNorm_nonneg w
      have hwCe : AMSpaceElem.le w (AMSpaceElem.smul C AMSpaceElem.unit) := fun x hx =>
        Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm w hx)
      have h1 : AMSpaceElem.le (bandProj u hu w) (AMSpaceElem.smul C c) := by
        have := bandProj_mono u hu hwCe
        rwa [bandProj_smul] at this
      have h2 : AMSpaceElem.le (bandProj c hc.1 w) (AMSpaceElem.smul C c) := by
        have := bandProj_mono c hc.1 hwCe
        rwa [bandProj_smul, bandProj_comp_eq c hc] at this
      -- P_c(P_u(w)) = P_u(w) since 0 ≤ P_u(w) ≤ C c!
      have hfix_c : ∀ {v : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero v →
          AMSpaceElem.le v (AMSpaceElem.smul C c) → bandProj c hc.1 v = v := by
        intro v hv0 hvCc
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self c hc.1 hv0)
        rw [bandProj_of_nonneg c hc.1 hv0]
        rcases Real.exists_nat_gt C with ⟨N, hN⟩
        have hvNc : AMSpaceElem.le v ((amSpaceBL X φ).smul (Real.ofNat N) c) := by
          apply (amSpaceBL X φ).le_trans hvCc
          have hdiff : 0 ≤ Real.ofNat N - C := by
            have := Real.add_le_add_right hN.1 (-C); rwa [Real.add_right_neg] at this
          have h3 := (amSpaceBL X φ).smul_nonneg hdiff hc.1
          rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h3
          have := (amSpaceBL X φ).add_le_add_right h3 (AMSpaceElem.smul C c)
          rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
               (amSpaceBL X φ).toRealVecSpace.add_zero] at this
        have hstep := le_bandProjPos c hc.1 v N
        have heq' : (amSpaceBL X φ).inf v ((amSpaceBL X φ).smul (Real.ofNat N) c) = v :=
          (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) hvNc)
        rwa [heq'] at hstep
      -- Similarly P_u(v) = v for 0 ≤ v ≤ C c (since P_u(C c) = C c and P_u(v) ≤ v, P_u(C c - v) ≤ C c - v)!
      have hfix_u : ∀ {v : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero v →
          AMSpaceElem.le v (AMSpaceElem.smul C c) → bandProj u hu v = v := by
        intro v hv0 hvCc
        have hrem0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).add (AMSpaceElem.smul C c) ((amSpaceBL X φ).neg v)) := by
          have := (amSpaceBL X φ).add_le_add_right hvCc ((amSpaceBL X φ).neg v)
          rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
        have hsum : (amSpaceBL X φ).add (bandProj u hu v)
            (bandProj u hu ((amSpaceBL X φ).add (AMSpaceElem.smul C c) ((amSpaceBL X φ).neg v))) =
            AMSpaceElem.smul C c := by
          change AMSpaceElem.add _ _ = _
          rw [← bandProj_add]
          have hcv : AMSpaceElem.add v ((amSpaceBL X φ).add (AMSpaceElem.smul C c) ((amSpaceBL X φ).neg v)) =
              AMSpaceElem.smul C c := by
            change (amSpaceBL X φ).add v ((amSpaceBL X φ).add (AMSpaceElem.smul C c) ((amSpaceBL X φ).neg v)) = _
            rw [(amSpaceBL X φ).add_comm v, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
                (amSpaceBL X φ).toRealVecSpace.add_zero]
          rw [hcv, bandProj_smul, bandProj_idem]
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self u hu hv0)
        have hle := (amSpaceBL X φ).add_le_add_left (bandProj_le_self u hu hrem0) (bandProj u hu v)
        rw [hsum] at hle
        have := (amSpaceBL X φ).add_le_add_right hle
          ((amSpaceBL X φ).neg ((amSpaceBL X φ).add (AMSpaceElem.smul C c) ((amSpaceBL X φ).neg v)))
        rw [(amSpaceBL X φ).add_assoc (bandProj u hu v), (amSpaceBL X φ).toRealVecSpace.add_right_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero, (amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg,
            ← (amSpaceBL X φ).add_assoc (AMSpaceElem.smul C c), (amSpaceBL X φ).toRealVecSpace.add_right_neg,
            (amSpaceBL X φ).zero_add] at this
        exact this
      apply (amSpaceBL X φ).le_antisymm
      · rw [← hfix_c (bandProj_nonneg u hu hw0) h1]
        exact bandProj_mono c hc.1 (bandProj_le_self u hu hw0)
      · rw [← hfix_u (bandProj_nonneg c hc.1 hw0) h2]
        exact bandProj_mono u hu (bandProj_le_self c hc.1 hw0)
    have hz := (amSpaceBL X φ).posPart_sub_negPart z
    have hp0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart z) :=
      (amSpaceBL X φ).le_sup_right z AMSpaceElem.zero
    have hn0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart z) :=
      (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg z) AMSpaceElem.zero
    have hneg1 : ∀ w, bandProj u hu (AMSpaceElem.neg w) = AMSpaceElem.neg (bandProj u hu w) := fun w => by
      have hsm : AMSpaceElem.neg w = AMSpaceElem.smul (-1) w := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul w
      rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
    have hneg2 : ∀ w, bandProj c hc.1 (AMSpaceElem.neg w) = AMSpaceElem.neg (bandProj c hc.1 w) := fun w => by
      have hsm : AMSpaceElem.neg w = AMSpaceElem.smul (-1) w := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul w
      rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
    have h1 := congrArg (bandProj u hu) hz
    have h2 := congrArg (bandProj c hc.1) hz
    rw [← h1, ← h2]
    change bandProj u hu (AMSpaceElem.add _ (AMSpaceElem.neg _)) =
           bandProj c hc.1 (AMSpaceElem.add _ (AMSpaceElem.neg _))
    rw [bandProj_add, hneg1, bandProj_add, hneg2, hpos hp0, hpos hn0]
  rw [hpc u1 hu1 m, hpc u2 hu2 m]
  have hcong : ∀ (a b : AMSpaceElem X φ)
      (ha : AMSpaceElem.le AMSpaceElem.zero a) (hb : AMSpaceElem.le AMSpaceElem.zero b),
      a = b → bandProj a ha m = bandProj b hb m := fun a b ha hb h => by subst h; rfl
  exact hcong _ _ _ _ heq

theorem comp_add_compl_proj_nonneg (c : AMSpaceElem X φ) (hc : IsComp c)
    {w : AMSpaceElem X φ} (hw0 : AMSpaceElem.le AMSpaceElem.zero w) :
    AMSpaceElem.add (bandProj c hc.1 w)
      (bandProj ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c))
        (by have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
            rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this) w) = w := by
  let d := (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)
  have hd0 : AMSpaceElem.le AMSpaceElem.zero d := by
    have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have hd_comp : IsComp d := by
    refine ⟨hd0, ?_, ?_⟩
    · have hnc : AMSpaceElem.le ((amSpaceBL X φ).neg c) AMSpaceElem.zero := by
        have := (amSpaceBL X φ).neg_le_neg hc.1; rwa [(amSpaceBL X φ).neg_zero] at this
      have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
      rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
    · have hemd : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg d) = c := by
        change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c))) = c
        rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg, ← (amSpaceBL X φ).add_assoc,
            (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).zero_add]
      rw [hemd]
      have hcomm : (amSpaceBL X φ).inf d c = (amSpaceBL X φ).inf c d :=
        (amSpaceBL X φ).le_antisymm
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
      rw [hcomm]; exact hc.2.2
  have he0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.unit (X := X) (φ := φ)) :=
    fun x hx => φ.map_nonneg hx
  have hpe : bandProj AMSpaceElem.unit he0 w = w := by
    let C := AMSpaceElem.amNorm w
    have hwCe : AMSpaceElem.le w (AMSpaceElem.smul C AMSpaceElem.unit) := fun x hx =>
      Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm w hx)
    apply (amSpaceBL X φ).le_antisymm (bandProj_le_self AMSpaceElem.unit he0 hw0)
    rw [bandProj_of_nonneg AMSpaceElem.unit he0 hw0]
    rcases Real.exists_nat_gt C with ⟨N, hN⟩
    have hwNe : AMSpaceElem.le w ((amSpaceBL X φ).smul (Real.ofNat N) AMSpaceElem.unit) := by
      apply (amSpaceBL X φ).le_trans hwCe
      have hdiff : 0 ≤ Real.ofNat N - C := by
        have := Real.add_le_add_right hN.1 (-C); rwa [Real.add_right_neg] at this
      have h3 := (amSpaceBL X φ).smul_nonneg hdiff he0
      rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h3
      have := (amSpaceBL X φ).add_le_add_right h3 (AMSpaceElem.smul C AMSpaceElem.unit)
      rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
           (amSpaceBL X φ).toRealVecSpace.add_zero] at this
    have hstep := le_bandProjPos AMSpaceElem.unit he0 w N
    have heq' : (amSpaceBL X φ).inf w ((amSpaceBL X φ).smul (Real.ofNat N) AMSpaceElem.unit) = w :=
      (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) hwNe)
    rwa [heq'] at hstep
  apply (amSpaceBL X φ).le_antisymm
  · have hdisj_w : (amSpaceBL X φ).inf (bandProj c hc.1 w) (bandProj d hd0 w) = AMSpaceElem.zero := by
      apply (amSpaceBL X φ).le_antisymm _
        ((amSpaceBL X φ).le_inf (bandProj_nonneg c hc.1 hw0) (bandProj_nonneg d hd0 hw0))
      let C := AMSpaceElem.amNorm w
      have hwCe : AMSpaceElem.le w (AMSpaceElem.smul C AMSpaceElem.unit) := fun x hx =>
        Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm w hx)
      have h1 : AMSpaceElem.le (bandProj c hc.1 w) (AMSpaceElem.smul C c) := by
        have := bandProj_mono c hc.1 hwCe; rwa [bandProj_smul, bandProj_comp_eq c hc] at this
      have h2 : AMSpaceElem.le (bandProj d hd0 w) (AMSpaceElem.smul C d) := by
        have := bandProj_mono d hd0 hwCe; rwa [bandProj_smul, bandProj_comp_eq d hd_comp] at this
      rcases Real.exists_nat_gt C with ⟨N, hN⟩
      have h1' : AMSpaceElem.le (bandProj c hc.1 w) ((amSpaceBL X φ).smul (Real.ofNat N) c) := by
        apply (amSpaceBL X φ).le_trans h1
        have hdiff : 0 ≤ Real.ofNat N - C := by
          have := Real.add_le_add_right hN.1 (-C); rwa [Real.add_right_neg] at this
        have h3 := (amSpaceBL X φ).smul_nonneg hdiff hc.1
        rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h3
        have := (amSpaceBL X φ).add_le_add_right h3 (AMSpaceElem.smul C c)
        rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
             (amSpaceBL X φ).toRealVecSpace.add_zero] at this
      have h2' : AMSpaceElem.le (bandProj d hd0 w) ((amSpaceBL X φ).smul (Real.ofNat N) d) := by
        apply (amSpaceBL X φ).le_trans h2
        have hdiff : 0 ≤ Real.ofNat N - C := by
          have := Real.add_le_add_right hN.1 (-C); rwa [Real.add_right_neg] at this
        have h3 := (amSpaceBL X φ).smul_nonneg hdiff hd0
        rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h3
        have := (amSpaceBL X φ).add_le_add_right h3 (AMSpaceElem.smul C d)
        rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
             (amSpaceBL X φ).toRealVecSpace.add_zero] at this
      have hinf_le : (amSpaceBL X φ).le
          ((amSpaceBL X φ).inf (bandProj c hc.1 w) (bandProj d hd0 w))
          ((amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) c) ((amSpaceBL X φ).smul (Real.ofNat N) d)) :=
        (amSpaceBL X φ).le_inf
          ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_left _ _) h1')
          ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) h2')
      have hN_nn : (0 : Real) ≤ Real.ofNat N := by
        rcases Nat.eq_zero_or_pos N with rfl | hNp
        · exact Real.le_refl 0
        · exact (Real.ofNat_pos hNp).1
      have hinf0 : (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) c) ((amSpaceBL X φ).smul (Real.ofNat N) d) =
          AMSpaceElem.zero := by
        have h1'' := BanachLattice.disjoint_inf_smul_nat (amSpaceBL X φ) hc.1 hd0 hc.2.2 N
        have hcomm : (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) d) c = AMSpaceElem.zero := by
          have : (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) d) c =
              (amSpaceBL X φ).inf c ((amSpaceBL X φ).smul (Real.ofNat N) d) :=
            (amSpaceBL X φ).le_antisymm
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          rw [this]; exact h1''
        have h2'' := BanachLattice.disjoint_inf_smul_nat (amSpaceBL X φ)
          ((amSpaceBL X φ).smul_nonneg hN_nn hd0) hc.1 hcomm N
        have hcomm2 : (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) c) ((amSpaceBL X φ).smul (Real.ofNat N) d) =
            (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat N) d) ((amSpaceBL X φ).smul (Real.ofNat N) c) :=
          (amSpaceBL X φ).le_antisymm
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        rw [hcomm2]; exact h2''
      rwa [hinf0] at hinf_le
    have hsup_eq := (amSpaceBL X φ).sup_add_inf (bandProj c hc.1 w) (bandProj d hd0 w)
    rw [hdisj_w, (amSpaceBL X φ).toRealVecSpace.add_zero] at hsup_eq
    change (amSpaceBL X φ).le ((amSpaceBL X φ).add (bandProj c hc.1 w) (bandProj d hd0 w)) w
    rw [← hsup_eq]
    exact (amSpaceBL X φ).sup_le (bandProj_le_self c hc.1 hw0) (bandProj_le_self d hd0 hw0)
  · have hpe_eq : w = bandProjPos AMSpaceElem.unit he0 w := by
      rw [← bandProj_of_nonneg AMSpaceElem.unit he0 hw0, hpe]
    rw [hpe_eq]
    apply bandProjPos_le; intro n
    have he_eq : AMSpaceElem.unit = (amSpaceBL X φ).add c d := by
      have h1 : (amSpaceBL X φ).add c ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c)) =
          AMSpaceElem.unit := by
        rw [(amSpaceBL X φ).add_comm c, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero]
      exact h1.symm
    have hn_nn : (0 : Real) ≤ Real.ofNat n := by
      rcases Nat.eq_zero_or_pos n with rfl | hnp
      · exact Real.le_refl 0
      · exact (Real.ofNat_pos hnp).1
    have hcomm : ∀ a b : AMSpaceElem X φ, (amSpaceBL X φ).inf a b = (amSpaceBL X φ).inf b a := fun a b =>
      (amSpaceBL X φ).le_antisymm
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
    have hinf_eq : (amSpaceBL X φ).inf w ((amSpaceBL X φ).smul (Real.ofNat n) AMSpaceElem.unit) =
        (amSpaceBL X φ).inf ((amSpaceBL X φ).add ((amSpaceBL X φ).smul (Real.ofNat n) c)
          ((amSpaceBL X φ).smul (Real.ofNat n) d)) w := by
      rw [hcomm w]
      have := congrArg (fun z => (amSpaceBL X φ).inf ((amSpaceBL X φ).smul (Real.ofNat n) z) w) he_eq
      rw [(amSpaceBL X φ).smul_add] at this
      exact this
    have hle1 := (amSpaceBL X φ).inf_add_le ((amSpaceBL X φ).smul_nonneg hn_nn hc.1)
      ((amSpaceBL X φ).smul_nonneg hn_nn hd0) hw0
    rw [hcomm ((amSpaceBL X φ).smul (Real.ofNat n) c) w,
        hcomm ((amSpaceBL X φ).smul (Real.ofNat n) d) w] at hle1
    rw [← hpe_eq, hinf_eq, bandProj_of_nonneg c hc.1 hw0, bandProj_of_nonneg d hd0 hw0]
    exact (amSpaceBL X φ).le_trans hle1
      ((amSpaceBL X φ).add_le_add (le_bandProjPos c hc.1 w n) (le_bandProjPos d hd0 w n))

theorem comp_add_compl_proj (c : AMSpaceElem X φ) (hc : IsComp c) (m : AMSpaceElem X φ) :
    AMSpaceElem.add (bandProj c hc.1 m)
      (bandProj ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c))
        (by have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
            rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this) m) = m := by
  let d := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)
  have hd0 : AMSpaceElem.le AMSpaceElem.zero d := by
    have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have hm := (amSpaceBL X φ).posPart_sub_negPart m
  have hp0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m) :=
    (amSpaceBL X φ).le_sup_right m AMSpaceElem.zero
  have hn0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m) :=
    (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg m) AMSpaceElem.zero
  have hneg_c : ∀ w, bandProj c hc.1 (AMSpaceElem.neg w) = AMSpaceElem.neg (bandProj c hc.1 w) := fun w => by
    have hsm : AMSpaceElem.neg w = AMSpaceElem.smul (-1) w := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul w
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have hneg_d : ∀ w, bandProj d hd0 (AMSpaceElem.neg w) = AMSpaceElem.neg (bandProj d hd0 w) := fun w => by
    have hsm : AMSpaceElem.neg w = AMSpaceElem.smul (-1) w := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul w
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have hsum_pos := comp_add_compl_proj_nonneg c hc hp0
  have hsum_neg := comp_add_compl_proj_nonneg c hc hn0
  have hpc : bandProj c hc.1 m = AMSpaceElem.add (bandProj c hc.1 ((amSpaceBL X φ).posPart m))
      (AMSpaceElem.neg (bandProj c hc.1 ((amSpaceBL X φ).negPart m))) := by
    have h := congrArg (bandProj c hc.1) hm
    rw [← h]; exact (bandProj_add c hc.1 _ _).trans (congrArg (AMSpaceElem.add _) (hneg_c _))
  have hpd : bandProj d hd0 m = AMSpaceElem.add (bandProj d hd0 ((amSpaceBL X φ).posPart m))
      (AMSpaceElem.neg (bandProj d hd0 ((amSpaceBL X φ).negPart m))) := by
    have h := congrArg (bandProj d hd0) hm
    rw [← h]; exact (bandProj_add d hd0 _ _).trans (congrArg (AMSpaceElem.add _) (hneg_d _))
  apply AMSpaceElem.ext; intro x
  have h1 := congrArg (fun z => z.toFun x) hpc
  have h2 := congrArg (fun z => z.toFun x) hpd
  have h3 := congrArg (fun z => z.toFun x) hsum_pos
  have h4 := congrArg (fun z => z.toFun x) hsum_neg
  have h5 := congrArg (fun z => z.toFun x) hm
  change (bandProj c hc.1 m).toFun x + (bandProj d hd0 m).toFun x = m.toFun x
  change (bandProj c hc.1 m).toFun x = _ + -_ at h1
  change (bandProj d hd0 m).toFun x = _ + -_ at h2
  change _ + _ = ((amSpaceBL X φ).posPart m).toFun x at h3
  change _ + _ = ((amSpaceBL X φ).negPart m).toFun x at h4
  change ((amSpaceBL X φ).posPart m).toFun x + -((amSpaceBL X φ).negPart m).toFun x = m.toFun x at h5
  rw [h1, h2, ← h5, ← h3, ← h4, Real.neg_add]
  rw [Real.add_assoc ((bandProj c hc.1 ((amSpaceBL X φ).posPart m)).toFun x),
      ← Real.add_assoc (-((bandProj c hc.1 ((amSpaceBL X φ).negPart m)).toFun x)),
      Real.add_comm (-((bandProj c hc.1 ((amSpaceBL X φ).negPart m)).toFun x))
        ((bandProj d hd0 ((amSpaceBL X φ).posPart m)).toFun x),
      Real.add_assoc ((bandProj d hd0 ((amSpaceBL X φ).posPart m)).toFun x),
      ← Real.add_assoc ((bandProj c hc.1 ((amSpaceBL X φ).posPart m)).toFun x)]

-- Component intersection and commutativity of component band projections
theorem comp_inf_isComp {c1 c2 : AMSpaceElem X φ} (hc1 : IsComp c1) (hc2 : IsComp c2) :
    IsComp ((amSpaceBL X φ).inf c1 c2) := by
  -- Show c1 ∧ c2 = P_{c1}(c2), then use bandProj_unit_isComp!
  have heq : (amSpaceBL X φ).inf c1 c2 = bandProj c1 hc1.1 c2 := by
    apply (amSpaceBL X φ).le_antisymm
    · have h0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).inf c1 c2) :=
        (amSpaceBL X φ).le_inf hc1.1 hc2.1
      have hfix : bandProj c1 hc1.1 ((amSpaceBL X φ).inf c1 c2) = (amSpaceBL X φ).inf c1 c2 := by
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self c1 hc1.1 h0)
        rw [bandProj_of_nonneg c1 hc1.1 h0]
        have h1 := le_bandProjPos c1 hc1.1 ((amSpaceBL X φ).inf c1 c2) 1
        have h1eq : (amSpaceBL X φ).inf ((amSpaceBL X φ).inf c1 c2) ((amSpaceBL X φ).smul (Real.ofNat 1) c1) =
            (amSpaceBL X φ).inf c1 c2 := by
          change (amSpaceBL X φ).inf _ ((amSpaceBL X φ).smul 1 c1) = _
          rw [(amSpaceBL X φ).one_smul]
          exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).inf_le_left _ _))
        rwa [h1eq] at h1
      rw [← hfix]
      exact bandProj_mono c1 hc1.1 ((amSpaceBL X φ).inf_le_right _ _)
    · apply (amSpaceBL X φ).le_inf
      · have := bandProj_mono c1 hc1.1 hc2.2.1; rwa [bandProj_comp_eq c1 hc1] at this
      · exact bandProj_le_self c1 hc1.1 hc2.1
  have h1 := bandProj_unit_isComp ((amSpaceBL X φ).inf c1 c2) ((amSpaceBL X φ).le_inf hc1.1 hc2.1)
  have hunit : bandProj ((amSpaceBL X φ).inf c1 c2) ((amSpaceBL X φ).le_inf hc1.1 hc2.1) AMSpaceElem.unit =
      (amSpaceBL X φ).inf c1 c2 := by
    have he0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.unit (X := X) (φ := φ)) :=
      fun x hx => φ.map_nonneg hx
    apply (amSpaceBL X φ).le_antisymm
    · apply (amSpaceBL X φ).le_inf
      · have hle : AMSpaceElem.le (bandProj ((amSpaceBL X φ).inf c1 c2) ((amSpaceBL X φ).le_inf hc1.1 hc2.1) AMSpaceElem.unit)
            (bandProj c1 hc1.1 AMSpaceElem.unit) := by
          rw [bandProj_of_nonneg _ _ he0, bandProj_of_nonneg _ _ he0]
          apply bandProjPos_le; intro n
          have hn_nn : (0 : Real) ≤ Real.ofNat n := by
            rcases Nat.eq_zero_or_pos n with rfl | hnp
            · exact Real.le_refl 0
            · exact (Real.ofNat_pos hnp).1
          exact (amSpaceBL X φ).le_trans
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
              ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _)
                ((amSpaceBL X φ).smul_le_smul_of_nonneg hn_nn ((amSpaceBL X φ).inf_le_left _ _))))
            (le_bandProjPos c1 hc1.1 AMSpaceElem.unit n)
        rwa [bandProj_comp_eq c1 hc1] at hle
      · have hle : AMSpaceElem.le (bandProj ((amSpaceBL X φ).inf c1 c2) ((amSpaceBL X φ).le_inf hc1.1 hc2.1) AMSpaceElem.unit)
            (bandProj c2 hc2.1 AMSpaceElem.unit) := by
          rw [bandProj_of_nonneg _ _ he0, bandProj_of_nonneg _ _ he0]
          apply bandProjPos_le; intro n
          have hn_nn : (0 : Real) ≤ Real.ofNat n := by
            rcases Nat.eq_zero_or_pos n with rfl | hnp
            · exact Real.le_refl 0
            · exact (Real.ofNat_pos hnp).1
          exact (amSpaceBL X φ).le_trans
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
              ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _)
                ((amSpaceBL X φ).smul_le_smul_of_nonneg hn_nn ((amSpaceBL X φ).inf_le_right _ _))))
            (le_bandProjPos c2 hc2.1 AMSpaceElem.unit n)
        rwa [bandProj_comp_eq c2 hc2] at hle
    · have h0 := (amSpaceBL X φ).le_inf hc1.1 hc2.1
      have hself := bandProj_self ((amSpaceBL X φ).inf c1 c2) h0
      have hmono := bandProj_mono ((amSpaceBL X φ).inf c1 c2) h0
        ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_left c1 c2) hc1.2.1)
      rwa [hself] at hmono
  rwa [hunit] at h1

theorem bandProj_comp_comp {c1 c2 : AMSpaceElem X φ} (hc1 : IsComp c1) (hc2 : IsComp c2)
    (m : AMSpaceElem X φ) :
    bandProj ((amSpaceBL X φ).inf c1 c2) (comp_inf_isComp hc1 hc2).1 m =
    bandProj c1 hc1.1 (bandProj c2 hc2.1 m) := by
  -- Prove for m ≥ 0 first: both are ≤ P_{c1}(m) and ≤ P_{c2}(m), and P_{c1}(P_{c2}(m)) = P_{c1 ∧ c2}(m)!
  have hpos : ∀ {w : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero w →
      bandProj ((amSpaceBL X φ).inf c1 c2) (comp_inf_isComp hc1 hc2).1 w =
      bandProj c1 hc1.1 (bandProj c2 hc2.1 w) := by
    intro w hw0
    have hc12 := comp_inf_isComp hc1 hc2
    have hle1 : ∀ {u v : AMSpaceElem X φ} (hu : AMSpaceElem.le AMSpaceElem.zero u)
        (hv : AMSpaceElem.le AMSpaceElem.zero v), AMSpaceElem.le u v →
        ∀ {z}, AMSpaceElem.le AMSpaceElem.zero z → AMSpaceElem.le (bandProj u hu z) (bandProj v hv z) := by
      intro u v hu hv huv z hz0
      rw [bandProj_of_nonneg u hu hz0, bandProj_of_nonneg v hv hz0]
      apply bandProjPos_le; intro n
      have hn_nn : (0 : Real) ≤ Real.ofNat n := by
        rcases Nat.eq_zero_or_pos n with rfl | hnp
        · exact Real.le_refl 0
        · exact (Real.ofNat_pos hnp).1
      exact (amSpaceBL X φ).le_trans
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
          ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _)
            ((amSpaceBL X φ).smul_le_smul_of_nonneg hn_nn huv)))
        (le_bandProjPos v hv z n)
    apply (amSpaceBL X φ).le_antisymm
    · have h1 := hle1 hc12.1 hc2.1 ((amSpaceBL X φ).inf_le_right _ _) hw0
      have h2 := bandProj_mono c1 hc1.1 h1
      have hfix : bandProj c1 hc1.1 (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w) =
          bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w := by
        have hstep := hle1 hc12.1 hc1.1 ((amSpaceBL X φ).inf_le_left _ _) hw0
        -- Since 0 ≤ P_{c1∧c2}(w) ≤ P_{c1}(w) and P_{c1} is idempotent:
        have hdiff0 : AMSpaceElem.le AMSpaceElem.zero
            ((amSpaceBL X φ).add (bandProj c1 hc1.1 w) ((amSpaceBL X φ).neg (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))) := by
          have := (amSpaceBL X φ).add_le_add_right hstep ((amSpaceBL X φ).neg (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))
          rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self c1 hc1.1 (bandProj_nonneg _ hc12.1 hw0))
        have hsum : (amSpaceBL X φ).add (bandProj c1 hc1.1 (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))
            (bandProj c1 hc1.1 ((amSpaceBL X φ).add (bandProj c1 hc1.1 w) ((amSpaceBL X φ).neg (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w)))) =
            bandProj c1 hc1.1 w := by
          change AMSpaceElem.add _ _ = _
          rw [← bandProj_add]
          have hcancel : AMSpaceElem.add (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w)
              ((amSpaceBL X φ).add (bandProj c1 hc1.1 w) ((amSpaceBL X φ).neg (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))) =
              bandProj c1 hc1.1 w := by
            change (amSpaceBL X φ).add _ ((amSpaceBL X φ).add _ ((amSpaceBL X φ).neg _)) = _
            rw [(amSpaceBL X φ).add_comm (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w),
                (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).toRealVecSpace.add_zero]
          rw [hcancel, bandProj_idem]
        have hle := (amSpaceBL X φ).add_le_add_left (bandProj_le_self c1 hc1.1 hdiff0)
          (bandProj c1 hc1.1 (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))
        rw [hsum] at hle
        have := (amSpaceBL X φ).add_le_add_right hle
          ((amSpaceBL X φ).neg ((amSpaceBL X φ).add (bandProj c1 hc1.1 w) ((amSpaceBL X φ).neg (bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 w))))
        rw [(amSpaceBL X φ).add_assoc (bandProj c1 hc1.1 _), (amSpaceBL X φ).toRealVecSpace.add_right_neg,
            (amSpaceBL X φ).toRealVecSpace.add_zero, (amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg,
            ← (amSpaceBL X φ).add_assoc (bandProj c1 hc1.1 w), (amSpaceBL X φ).toRealVecSpace.add_right_neg,
            (amSpaceBL X φ).zero_add] at this
        exact this
      rwa [hfix] at h2
    · -- P_{c1}(P_{c2}(w)) ≤ C • (c1 ∧ c2), so P_{c1 ∧ c2}(P_{c1}(P_{c2}(w))) = P_{c1}(P_{c2}(w))!
      let C := AMSpaceElem.amNorm w
      have hwCe : AMSpaceElem.le w (AMSpaceElem.smul C AMSpaceElem.unit) := fun x hx =>
        Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm w hx)
      have hb1 : AMSpaceElem.le (bandProj c1 hc1.1 (bandProj c2 hc2.1 w)) (AMSpaceElem.smul C c1) := by
        have h1 := bandProj_mono c1 hc1.1 ((amSpaceBL X φ).le_trans (bandProj_le_self c2 hc2.1 hw0) hwCe)
        rwa [bandProj_smul, bandProj_comp_eq c1 hc1] at h1
      have hb2 : AMSpaceElem.le (bandProj c1 hc1.1 (bandProj c2 hc2.1 w)) (AMSpaceElem.smul C c2) := by
        have h1 := (amSpaceBL X φ).le_trans (bandProj_le_self c1 hc1.1 (bandProj_nonneg c2 hc2.1 hw0))
          (bandProj_mono c2 hc2.1 hwCe)
        rwa [bandProj_smul, bandProj_comp_eq c2 hc2] at h1
      have hsmul_inf : (amSpaceBL X φ).smul C ((amSpaceBL X φ).inf c1 c2) =
          (amSpaceBL X φ).inf (AMSpaceElem.smul C c1) (AMSpaceElem.smul C c2) := by
        unfold BanachLattice.inf
        rw [(amSpaceBL X φ).toRealVecSpace.smul_neg, (amSpaceBL X φ).smul_sup (AMSpaceElem.amNorm_nonneg w),
            (amSpaceBL X φ).toRealVecSpace.smul_neg, (amSpaceBL X φ).toRealVecSpace.smul_neg]
      have hb12 : AMSpaceElem.le (bandProj c1 hc1.1 (bandProj c2 hc2.1 w))
          (AMSpaceElem.smul C ((amSpaceBL X φ).inf c1 c2)) := by
        change (amSpaceBL X φ).le _ ((amSpaceBL X φ).smul C ((amSpaceBL X φ).inf c1 c2))
        rw [hsmul_inf]; exact (amSpaceBL X φ).le_inf hb1 hb2
      have hfix : bandProj ((amSpaceBL X φ).inf c1 c2) hc12.1 (bandProj c1 hc1.1 (bandProj c2 hc2.1 w)) =
          bandProj c1 hc1.1 (bandProj c2 hc2.1 w) := by
        have hv0 := bandProj_nonneg c1 hc1.1 (bandProj_nonneg c2 hc2.1 hw0)
        apply (amSpaceBL X φ).le_antisymm (bandProj_le_self _ hc12.1 hv0)
        rw [bandProj_of_nonneg _ hc12.1 hv0]
        rcases Real.exists_nat_gt C with ⟨N, hN⟩
        have hvN : AMSpaceElem.le (bandProj c1 hc1.1 (bandProj c2 hc2.1 w))
            ((amSpaceBL X φ).smul (Real.ofNat N) ((amSpaceBL X φ).inf c1 c2)) := by
          apply (amSpaceBL X φ).le_trans hb12
          have hdiff : 0 ≤ Real.ofNat N - C := by
            have := Real.add_le_add_right hN.1 (-C); rwa [Real.add_right_neg] at this
          have h3 := (amSpaceBL X φ).smul_nonneg hdiff hc12.1
          rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul] at h3
          have := (amSpaceBL X φ).add_le_add_right h3 (AMSpaceElem.smul C ((amSpaceBL X φ).inf c1 c2))
          rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
               (amSpaceBL X φ).toRealVecSpace.add_zero] at this
        have hstep := le_bandProjPos ((amSpaceBL X φ).inf c1 c2) hc12.1 (bandProj c1 hc1.1 (bandProj c2 hc2.1 w)) N
        have heq' : (amSpaceBL X φ).inf (bandProj c1 hc1.1 (bandProj c2 hc2.1 w))
            ((amSpaceBL X φ).smul (Real.ofNat N) ((amSpaceBL X φ).inf c1 c2)) =
            bandProj c1 hc1.1 (bandProj c2 hc2.1 w) :=
          (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) hvN)
        rwa [heq'] at hstep
      rw [← hfix]
      exact bandProj_mono _ hc12.1
        ((amSpaceBL X φ).le_trans (bandProj_le_self c1 hc1.1 (bandProj_nonneg c2 hc2.1 hw0))
          (bandProj_le_self c2 hc2.1 hw0))
  have hm := (amSpaceBL X φ).posPart_sub_negPart m
  have hp0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m) :=
    (amSpaceBL X φ).le_sup_right m AMSpaceElem.zero
  have hn0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m) :=
    (amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg m) AMSpaceElem.zero
  have hneg : ∀ (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u) (w : AMSpaceElem X φ),
      bandProj u hu (AMSpaceElem.neg w) = AMSpaceElem.neg (bandProj u hu w) := fun u hu w => by
    have hsm : AMSpaceElem.neg w = AMSpaceElem.smul (-1) w := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul w
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have h1 := congrArg (bandProj ((amSpaceBL X φ).inf c1 c2) (comp_inf_isComp hc1 hc2).1) hm
  have h2 := congrArg (fun z => bandProj c1 hc1.1 (bandProj c2 hc2.1 z)) hm
  rw [← h1, ← h2]
  change bandProj ((amSpaceBL X φ).inf c1 c2) (comp_inf_isComp hc1 hc2).1 (AMSpaceElem.add _ (AMSpaceElem.neg _)) =
         bandProj c1 hc1.1 (bandProj c2 hc2.1 (AMSpaceElem.add _ (AMSpaceElem.neg _)))
  rw [bandProj_add, hneg, bandProj_add, hneg, bandProj_add, hneg, hpos hp0, hpos hn0]

-- State supported on any nonzero component c of e
theorem exists_state_on_comp {c : AMSpaceElem X φ} (hc : IsComp c) (hne : c ≠ AMSpaceElem.zero) :
    ∃ ω : AMSpaceElem X φ → Real,
      (∀ m1 m2, ω (AMSpaceElem.add m1 m2) = ω m1 + ω m2) ∧
      (∀ a m, ω (AMSpaceElem.smul a m) = a * ω m) ∧
      (∀ {m}, AMSpaceElem.le AMSpaceElem.zero m → 0 ≤ ω m) ∧
      ω AMSpaceElem.unit = 1 ∧
      ω c = 1 ∧
      (∀ m, ω m = ω (bandProj c hc.1 m)) := by
  -- First prove amNorm c = 1
  have hnorm_c : AMSpaceElem.amNorm c = 1 := by
    apply Real.le_antisymm
    · exact AMSpaceElem.amNorm_le c Real.zero_lt_one.1 fun x hx => by
        rw [Real.abs_of_nonneg (hc.1 x hx), Real.one_mul]; exact hc.2.1 x hx
    · apply Classical.byContradiction; intro hlt
      have hlt1 : AMSpaceElem.amNorm c < 1 := (Real.lt_or_ge (AMSpaceElem.amNorm c) 1).resolve_right hlt
      have hce : AMSpaceElem.le c (AMSpaceElem.smul (AMSpaceElem.amNorm c) AMSpaceElem.unit) := fun x hx =>
        Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm c hx)
      have hcc : AMSpaceElem.le c (AMSpaceElem.smul (AMSpaceElem.amNorm c) c) := by
        have := bandProj_mono c hc.1 hce
        rwa [bandProj_self, bandProj_smul, bandProj_comp_eq c hc] at this
      have hdiff : 0 < 1 - AMSpaceElem.amNorm c := by
        have := Real.add_lt_add_right hlt1 (-AMSpaceElem.amNorm c); rwa [Real.add_right_neg] at this
      have hc0 : AMSpaceElem.le c AMSpaceElem.zero := by
        have h1 : AMSpaceElem.le ((amSpaceBL X φ).smul (1 - AMSpaceElem.amNorm c) c) AMSpaceElem.zero := by
          rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).one_smul,
              (amSpaceBL X φ).toRealVecSpace.neg_smul]
          have := (amSpaceBL X φ).add_le_add_right hcc ((amSpaceBL X φ).neg (AMSpaceElem.smul (AMSpaceElem.amNorm c) c))
          rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
        have h2 := (amSpaceBL X φ).smul_le_smul_of_nonneg (Real.inv_pos hdiff).1 h1
        rwa [← (amSpaceBL X φ).mul_smul, Real.mul_comm, Real.mul_inv_cancel (Ne.symm hdiff.2),
             (amSpaceBL X φ).one_smul, (amSpaceBL X φ).toRealVecSpace.smul_zero] at h2
      exact hne ((amSpaceBL X φ).le_antisymm hc0 hc.1)
  -- Apply Hahn-Banach with p(m) = amNorm (posPart (bandProj c m))
  let p : Sublinear (amSpaceBL X φ).toRealVecSpace := {
    toFun m := AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 m))
    add_le m1 m2 := by
      change AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.add m1 m2))) ≤ _
      rw [bandProj_add]
      have hle : AMSpaceElem.le ((amSpaceBL X φ).posPart (AMSpaceElem.add (bandProj c hc.1 m1) (bandProj c hc.1 m2)))
          ((amSpaceBL X φ).add ((amSpaceBL X φ).posPart (bandProj c hc.1 m1))
            ((amSpaceBL X φ).posPart (bandProj c hc.1 m2))) := by
        apply (amSpaceBL X φ).sup_le
        · exact (amSpaceBL X φ).add_le_add ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).le_sup_left _ _)
        · have := (amSpaceBL X φ).add_le_add ((amSpaceBL X φ).le_sup_right (bandProj c hc.1 m1) AMSpaceElem.zero)
            ((amSpaceBL X φ).le_sup_right (bandProj c hc.1 m2) AMSpaceElem.zero)
          rwa [(amSpaceBL X φ).zero_add] at this
      exact Real.le_trans ((amSpaceBL X φ).norm_mono_nonneg ((amSpaceBL X φ).le_sup_right _ _) hle)
        ((amSpaceBL X φ).norm_add_le _ _)
    pos_smul a m ha := by
      change AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.smul a m))) = _
      rw [bandProj_smul]
      unfold BanachLattice.posPart
      have hsup := (amSpaceBL X φ).smul_sup ha (bandProj c hc.1 m) AMSpaceElem.zero
      rw [(amSpaceBL X φ).toRealVecSpace.smul_zero] at hsup
      rw [← hsup]
      have := (amSpaceBL X φ).norm_smul a ((amSpaceBL X φ).sup (bandProj c hc.1 m) AMSpaceElem.zero)
      rwa [Real.abs_of_nonneg ha] at this
  }
  let W : Subspace (amSpaceBL X φ).toRealVecSpace := {
    mem m := ∃ t : Real, m = AMSpaceElem.smul t c
    zero_mem := ⟨0, ((amSpaceBL X φ).toRealVecSpace.zero_smul c).symm⟩
    add_mem := fun {_ _} ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [h1, h2]; exact ((amSpaceBL X φ).add_smul t1 t2 c).symm⟩
    smul_mem := fun a {_} ⟨t, h⟩ => ⟨a * t, by rw [h]; exact ((amSpaceBL X φ).mul_smul a t c).symm⟩
  }
  have huniq : ∀ t1 t2 : Real, AMSpaceElem.smul t1 c = AMSpaceElem.smul t2 c → t1 = t2 := fun t1 t2 heq =>
    Classical.byContradiction fun hne' => by
      have hdiff : t1 - t2 ≠ 0 := fun h0 => hne' (by
        have := congrArg (· + t2) h0
        rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this)
      have h1 : (amSpaceBL X φ).smul (t1 - t2) c = AMSpaceElem.zero := by
        rw [Real.sub_eq_add_neg, (amSpaceBL X φ).add_smul, (amSpaceBL X φ).toRealVecSpace.neg_smul]
        change (amSpaceBL X φ).add (AMSpaceElem.smul t1 c) ((amSpaceBL X φ).neg (AMSpaceElem.smul t2 c)) = _
        rw [heq]; exact (amSpaceBL X φ).toRealVecSpace.add_right_neg _
      have h2 := congrArg ((amSpaceBL X φ).smul (Real.inv (t1 - t2))) h1
      rw [← (amSpaceBL X φ).mul_smul, Real.mul_comm, Real.mul_inv_cancel hdiff,
          (amSpaceBL X φ).one_smul, (amSpaceBL X φ).toRealVecSpace.smul_zero] at h2
      exact hne h2
  let f0 : AMSpaceElem X φ → Real := fun m => if hm : W.mem m then Classical.choose hm else 0
  have hf0_eq : ∀ t : Real, f0 (AMSpaceElem.smul t c) = t := fun t => by
    have hmem : W.mem (AMSpaceElem.smul t c) := ⟨t, rfl⟩
    change (if hm : W.mem (AMSpaceElem.smul t c) then _ else 0) = t
    rw [dite_eq_left hmem]
    exact huniq _ t (Classical.choose_spec hmem).symm
  rcases hahn_banach p W f0
    (fun {_ _} ⟨t1, h1⟩ ⟨t2, h2⟩ => by
      rw [h1, h2]
      have hadd : (amSpaceBL X φ).add (AMSpaceElem.smul t1 c) (AMSpaceElem.smul t2 c) = AMSpaceElem.smul (t1 + t2) c :=
        ((amSpaceBL X φ).add_smul t1 t2 c).symm
      rw [hadd, hf0_eq, hf0_eq, hf0_eq])
    (fun a {_} ⟨t, h⟩ => by
      rw [h]
      have hsm : (amSpaceBL X φ).smul a (AMSpaceElem.smul t c) = AMSpaceElem.smul (a * t) c :=
        ((amSpaceBL X φ).mul_smul a t c).symm
      rw [hsm, hf0_eq, hf0_eq])
    (fun {_} ⟨t, h⟩ => by
      rw [h, hf0_eq]
      change t ≤ AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.smul t c)))
      rw [bandProj_smul, bandProj_self]
      by_cases ht : 0 ≤ t
      · have hpos : (amSpaceBL X φ).posPart (AMSpaceElem.smul t c) = AMSpaceElem.smul t c :=
          (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).smul_nonneg ht hc.1))
            ((amSpaceBL X φ).le_sup_left _ _)
        rw [hpos]
        have := (amSpaceBL X φ).norm_smul t c
        change AMSpaceElem.amNorm (AMSpaceElem.smul t c) = Real.abs t * AMSpaceElem.amNorm c at this
        rw [this, Real.abs_of_nonneg ht, hnorm_c, Real.mul_one]; exact Real.le_refl t
      · have ht' : t < 0 := (Real.lt_or_ge t 0).resolve_right ht
        exact Real.le_trans ht'.1 (AMSpaceElem.amNorm_nonneg _)) with ⟨ω, hω_add, hω_smul, hω_le, hω_ext⟩
  have hnorm0 : AMSpaceElem.amNorm (AMSpaceElem.zero (X := X) (φ := φ)) = 0 := (amSpaceBL X φ).norm_zero
  have hω_nonneg : ∀ {m}, AMSpaceElem.le AMSpaceElem.zero m → 0 ≤ ω m := by
    intro m hm
    have hnm : AMSpaceElem.le (bandProj c hc.1 (AMSpaceElem.neg m)) AMSpaceElem.zero := by
      have hneg : bandProj c hc.1 (AMSpaceElem.neg m) = AMSpaceElem.neg (bandProj c hc.1 m) := by
        have hsm : AMSpaceElem.neg m = AMSpaceElem.smul (-1) m := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m
        rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
      rw [hneg]
      have := (amSpaceBL X φ).neg_le_neg (bandProj_nonneg c hc.1 hm)
      rwa [(amSpaceBL X φ).neg_zero] at this
    have hpos0 : (amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.neg m)) = AMSpaceElem.zero :=
      (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le hnm ((amSpaceBL X φ).le_refl _)) ((amSpaceBL X φ).le_sup_right _ _)
    have h1 := hω_le (AMSpaceElem.neg m)
    change ω (AMSpaceElem.neg m) ≤ AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.neg m))) at h1
    rw [hpos0, hnorm0] at h1
    have hsm : AMSpaceElem.neg m = AMSpaceElem.smul (-1) m := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m
    rw [hsm, hω_smul, Real.neg_mul, Real.one_mul] at h1
    have := Real.neg_le_neg h1; rwa [Real.neg_neg, Real.neg_zero] at this
  have hω_c : ω c = 1 := by
    have hmem : W.mem c := ⟨1, ((amSpaceBL X φ).one_smul c).symm⟩
    rw [hω_ext c hmem]
    have := hf0_eq 1
    rwa [show AMSpaceElem.smul 1 c = c from (amSpaceBL X φ).one_smul c] at this
  have hω_proj : ∀ m, ω m = ω (bandProj c hc.1 m) := by
    intro m
    let d := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)
    have hd0 : AMSpaceElem.le AMSpaceElem.zero d := by
      have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hproj_zero : ∀ z, bandProj c hc.1 z = AMSpaceElem.zero → ω z = 0 := fun z hz => by
      have h1 := hω_le z
      change ω z ≤ AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 z)) at h1
      rw [hz] at h1
      have hpos0 : (amSpaceBL X φ).posPart AMSpaceElem.zero = AMSpaceElem.zero :=
        (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_refl _))
          ((amSpaceBL X φ).le_sup_right _ _)
      rw [hpos0, hnorm0] at h1
      have h2 := hω_le (AMSpaceElem.neg z)
      have hneg_z : bandProj c hc.1 (AMSpaceElem.neg z) = AMSpaceElem.zero := by
        have hsm : AMSpaceElem.neg z = AMSpaceElem.smul (-1) z := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul z
        rw [hsm, bandProj_smul, hz]; exact (amSpaceBL X φ).toRealVecSpace.smul_zero (-1)
      change ω (AMSpaceElem.neg z) ≤ AMSpaceElem.amNorm ((amSpaceBL X φ).posPart (bandProj c hc.1 (AMSpaceElem.neg z))) at h2
      rw [hneg_z, hpos0, hnorm0] at h2
      have hsm : AMSpaceElem.neg z = AMSpaceElem.smul (-1) z := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul z
      rw [hsm, hω_smul, Real.neg_mul, Real.one_mul] at h2
      have h2' := Real.neg_le_neg h2; rw [Real.neg_neg, Real.neg_zero] at h2'
      exact Real.le_antisymm h1 h2'
    have hdiff_zero : bandProj c hc.1 (AMSpaceElem.add m (AMSpaceElem.neg (bandProj c hc.1 m))) = AMSpaceElem.zero := by
      rw [bandProj_add]
      have hneg : bandProj c hc.1 (AMSpaceElem.neg (bandProj c hc.1 m)) = AMSpaceElem.neg (bandProj c hc.1 (bandProj c hc.1 m)) := by
        have hsm : AMSpaceElem.neg (bandProj c hc.1 m) = AMSpaceElem.smul (-1) (bandProj c hc.1 m) :=
          (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
        rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
      rw [hneg, bandProj_idem]
      exact (amSpaceBL X φ).toRealVecSpace.add_right_neg _
    have h0 := hproj_zero _ hdiff_zero
    rw [hω_add] at h0
    have hsm : AMSpaceElem.neg (bandProj c hc.1 m) = AMSpaceElem.smul (-1) (bandProj c hc.1 m) :=
      (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
    rw [hsm, hω_smul, Real.neg_mul, Real.one_mul] at h0
    have := congrArg (· + ω (bandProj c hc.1 m)) h0
    rwa [Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
  exact ⟨ω, hω_add, hω_smul, hω_nonneg, by rw [hω_proj AMSpaceElem.unit, bandProj_comp_eq c hc, hω_c], hω_c, hω_proj⟩

theorem unit_isComp : IsComp (AMSpaceElem.unit (X := X) (φ := φ)) := by
  refine ⟨fun x hx => φ.map_nonneg hx, AMSpaceElem.le_refl _, ?_⟩
  rw [(amSpaceBL X φ).toRealVecSpace.add_right_neg]
  exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_right _ _)
    ((amSpaceBL X φ).le_inf (fun x hx => φ.map_nonneg hx) ((amSpaceBL X φ).le_refl _))

theorem comp_sub_isComp {c1 c2 : AMSpaceElem X φ} (hc1 : IsComp c1) (hc2 : IsComp c2)
    (hle : AMSpaceElem.le c2 c1) :
    IsComp (AMSpaceElem.add c1 (AMSpaceElem.neg c2)) := by
  -- c1 - c2 = c1 ∧ (e - c2)!
  let d2 := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c2)
  have hd2_0 : AMSpaceElem.le AMSpaceElem.zero d2 := by
    have := (amSpaceBL X φ).add_le_add_right hc2.2.1 ((amSpaceBL X φ).neg c2)
    rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
  have hd2_comp : IsComp d2 := by
    refine ⟨hd2_0, ?_, ?_⟩
    · have hnc : AMSpaceElem.le ((amSpaceBL X φ).neg c2) AMSpaceElem.zero := by
        have := (amSpaceBL X φ).neg_le_neg hc2.1; rwa [(amSpaceBL X φ).neg_zero] at this
      have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
      rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
    · have hemd : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg d2) = c2 := by
        change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg c2))) = c2
        rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg, ← (amSpaceBL X φ).add_assoc,
            (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).zero_add]
      rw [hemd]
      have hcomm : (amSpaceBL X φ).inf d2 c2 = (amSpaceBL X φ).inf c2 d2 :=
        (amSpaceBL X φ).le_antisymm
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
      rw [hcomm]; exact hc2.2.2
  have heq : AMSpaceElem.add c1 (AMSpaceElem.neg c2) = (amSpaceBL X φ).inf c1 d2 := by
    -- P_{c2}(c1) = c2 (since c2 ≤ c1 ≤ e and P_{c2}(e) = c2), so P_{d2}(c1) = c1 - P_{c2}(c1) = c1 - c2!
    -- Wait: also P_{d2}(c1) = c1 ∧ d2! Let's show c1 - c2 = P_{d2}(c1) = c1 ∧ d2 directly!
    have hpc2_c1 : bandProj c2 hc2.1 c1 = c2 := by
      apply (amSpaceBL X φ).le_antisymm
      · have := bandProj_mono c2 hc2.1 hc1.2.1; rwa [bandProj_comp_eq c2 hc2] at this
      · have := bandProj_mono c2 hc2.1 hle; rwa [bandProj_self] at this
    have hsum := comp_add_compl_proj c2 hc2 c1
    change AMSpaceElem.add (bandProj c2 hc2.1 c1) (bandProj d2 hd2_0 c1) = c1 at hsum
    rw [hpc2_c1] at hsum
    have hpd2_c1 : bandProj d2 hd2_0 c1 = AMSpaceElem.add c1 (AMSpaceElem.neg c2) := by
      have h := congrArg (fun w => (amSpaceBL X φ).add w ((amSpaceBL X φ).neg c2)) hsum
      change (amSpaceBL X φ).add ((amSpaceBL X φ).add c2 (bandProj d2 hd2_0 c1)) ((amSpaceBL X φ).neg c2) =
        (amSpaceBL X φ).add c1 ((amSpaceBL X φ).neg c2) at h
      rw [(amSpaceBL X φ).add_comm c2, (amSpaceBL X φ).add_assoc,
          (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero] at h
      exact h
    have hinf_eq : (amSpaceBL X φ).inf c1 d2 = bandProj d2 hd2_0 c1 := by
      apply (amSpaceBL X φ).le_antisymm
      · have h0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).inf c1 d2) :=
          (amSpaceBL X φ).le_inf hc1.1 hd2_0
        have hfix : bandProj d2 hd2_0 ((amSpaceBL X φ).inf c1 d2) = (amSpaceBL X φ).inf c1 d2 := by
          apply (amSpaceBL X φ).le_antisymm (bandProj_le_self d2 hd2_0 h0)
          rw [bandProj_of_nonneg d2 hd2_0 h0]
          have h1 := le_bandProjPos d2 hd2_0 ((amSpaceBL X φ).inf c1 d2) 1
          have h1eq : (amSpaceBL X φ).inf ((amSpaceBL X φ).inf c1 d2) ((amSpaceBL X φ).smul (Real.ofNat 1) d2) =
              (amSpaceBL X φ).inf c1 d2 := by
            change (amSpaceBL X φ).inf _ ((amSpaceBL X φ).smul 1 d2) = _
            rw [(amSpaceBL X φ).one_smul]
            exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).inf_le_right _ _))
          rwa [h1eq] at h1
        rw [← hfix]; exact bandProj_mono d2 hd2_0 ((amSpaceBL X φ).inf_le_left _ _)
      · apply (amSpaceBL X φ).le_inf (bandProj_le_self d2 hd2_0 hc1.1)
        have := bandProj_mono d2 hd2_0 hc1.2.1; rwa [bandProj_comp_eq d2 hd2_comp] at this
    rw [hinf_eq, hpd2_c1]
  rw [heq]; exact comp_inf_isComp hc1 hd2_comp

def sumAM (cs : List (AMSpaceElem X φ)) : AMSpaceElem X φ :=
  cs.foldr AMSpaceElem.add AMSpaceElem.zero

theorem bandProj_sumAM (u : AMSpaceElem X φ) (hu : AMSpaceElem.le AMSpaceElem.zero u)
    (cs : List (AMSpaceElem X φ)) :
    bandProj u hu (sumAM cs) = sumAM (cs.map (bandProj u hu)) := by
  induction cs with
  | nil =>
    change bandProj u hu AMSpaceElem.zero = AMSpaceElem.zero
    have := bandProj_smul u hu 0 AMSpaceElem.zero
    change bandProj u hu ((amSpaceBL X φ).smul 0 AMSpaceElem.zero) =
      (amSpaceBL X φ).smul 0 (bandProj u hu AMSpaceElem.zero) at this
    rwa [(amSpaceBL X φ).toRealVecSpace.zero_smul, (amSpaceBL X φ).toRealVecSpace.zero_smul] at this
  | cons a rest ih =>
    change bandProj u hu (AMSpaceElem.add a (sumAM rest)) = AMSpaceElem.add (bandProj u hu a) (sumAM (rest.map (bandProj u hu)))
    rw [bandProj_add, ih]

theorem sumAM_append (l1 l2 : List (AMSpaceElem X φ)) :
    sumAM (l1 ++ l2) = AMSpaceElem.add (sumAM l1) (sumAM l2) := by
  induction l1 with
  | nil => exact ((amSpaceBL X φ).zero_add _).symm
  | cons a rest ih =>
    change AMSpaceElem.add a (sumAM (rest ++ l2)) = AMSpaceElem.add (AMSpaceElem.add a (sumAM rest)) (sumAM l2)
    rw [ih]; exact ((amSpaceBL X φ).add_assoc _ _ _).symm

-- Spectral decomposition for a single element n ∈ M_φ
theorem freudenthal_single (n : AMSpaceElem X φ) {eps : Real} (heps : 0 < eps) :
    ∃ ds : List (AMSpaceElem X φ),
      (∀ d, d ∈ ds → IsComp d) ∧
      sumAM ds = AMSpaceElem.unit ∧
      (∀ d, d ∈ ds → ∃ hd : IsComp d, ∃ t : Real,
        AMSpaceElem.le (AMSpaceElem.smul t d) (bandProj d hd.1 n) ∧
        AMSpaceElem.le (bandProj d hd.1 n) (AMSpaceElem.smul (t + eps) d)) := by
  rcases Real.exists_nat_gt (AMSpaceElem.amNorm n) with ⟨R, hR⟩
  have h2R : 0 < Real.ofNat R + Real.ofNat R := by
    have hRpos : (0 : Real) < Real.ofNat R := Real.lt_of_le_of_lt (AMSpaceElem.amNorm_nonneg n) hR
    have := Real.add_lt_add_left hRpos (Real.ofNat R)
    exact Real.lt_trans hRpos (by rwa [Real.add_zero] at this)
  rcases Real.exists_nat_gt ((Real.ofNat R + Real.ofNat R) * Real.inv eps) with ⟨K, hK⟩
  let t : Nat → Real := fun k => -(Real.ofNat R) + Real.ofNat k * eps
  let u : Nat → AMSpaceElem X φ := fun k =>
    (amSpaceBL X φ).posPart (AMSpaceElem.add n (AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit)))
  have hu0 : ∀ k, AMSpaceElem.le AMSpaceElem.zero (u k) := fun k =>
    (amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero
  let c : Nat → AMSpaceElem X φ := fun k => bandProj (u k) (hu0 k) AMSpaceElem.unit
  have hc_comp : ∀ k, IsComp (c k) := fun k => bandProj_unit_isComp (u k) (hu0 k)
  -- Spectral inequalities: P_{c k}(n) ≥ t k • c k and P_{e - c k}(n) ≤ t k • (e - c k)
  have hspec_ge : ∀ k, AMSpaceElem.le (AMSpaceElem.smul (t k) (c k)) (bandProj (c k) (hc_comp k).1 n) := by
    intro k
    have hproj_eq : ∀ z, bandProj (c k) (hc_comp k).1 z = bandProj (u k) (hu0 k) z := fun z =>
      bandProj_eq_of_unit_eq (c k) (u k) (hc_comp k).1 (hu0 k) (bandProj_comp_eq (c k) (hc_comp k)) z
    rw [hproj_eq n]
    let m := AMSpaceElem.add n (AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit))
    have hdisj : (amSpaceBL X φ).inf ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m) = AMSpaceElem.zero := by
      -- posPart m + negPart m = |m| and posPart m - negPart m = m, while posPart m ∧ negPart m = 0!
      have h1 := (amSpaceBL X φ).sup_add_inf ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m)
      have hsup : (amSpaceBL X φ).sup ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m) = (amSpaceBL X φ).abs m := by
        apply (amSpaceBL X φ).le_antisymm
        · apply (amSpaceBL X φ).sup_le
          · exact (amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).abs_nonneg m)
          · exact (amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_right _ _) ((amSpaceBL X φ).abs_nonneg m)
        · exact (amSpaceBL X φ).sup_le
            ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).le_sup_left _ _))
            ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).le_sup_right _ _))
      rw [hsup, (amSpaceBL X φ).posPart_add_negPart] at h1
      have h2 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).neg ((amSpaceBL X φ).abs m)) w) h1
      rwa [← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).zero_add] at h2
    have hpm : bandProj (u k) (hu0 k) m = u k := by
      have hm := (amSpaceBL X φ).posPart_sub_negPart m
      have hneg : bandProj (u k) (hu0 k) (AMSpaceElem.neg ((amSpaceBL X φ).negPart m)) =
          AMSpaceElem.neg (bandProj (u k) (hu0 k) ((amSpaceBL X φ).negPart m)) := by
        have hsm : AMSpaceElem.neg ((amSpaceBL X φ).negPart m) = AMSpaceElem.smul (-1) ((amSpaceBL X φ).negPart m) :=
          (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
        rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
      have h1 := congrArg (bandProj (u k) (hu0 k)) hm
      rw [← h1]
      change bandProj (u k) (hu0 k) (AMSpaceElem.add (u k) (AMSpaceElem.neg ((amSpaceBL X φ).negPart m))) = u k
      have hdisj0 : bandProj (u k) (hu0 k) ((amSpaceBL X φ).negPart m) = AMSpaceElem.zero :=
        bandProj_of_disjoint (u k) (hu0 k) ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero) hdisj
      rw [bandProj_add, hneg, bandProj_self, hdisj0]
      change (amSpaceBL X φ).add (u k) ((amSpaceBL X φ).neg (amSpaceBL X φ).zero) = u k
      rw [(amSpaceBL X φ).neg_zero, (amSpaceBL X φ).toRealVecSpace.add_zero]
    have hge0 : AMSpaceElem.le AMSpaceElem.zero (bandProj (u k) (hu0 k) m) := by rw [hpm]; exact hu0 k
    dsimp only [m] at hge0
    have hneg_t : bandProj (u k) (hu0 k) (AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit)) =
        AMSpaceElem.neg (AMSpaceElem.smul (t k) (c k)) := by
      have hsm : AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit) =
          AMSpaceElem.smul (-1) (AMSpaceElem.smul (t k) AMSpaceElem.unit) :=
        (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
      rw [hsm, bandProj_smul, bandProj_smul]
      exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
    rw [bandProj_add, hneg_t] at hge0
    have := (amSpaceBL X φ).add_le_add_right hge0 (AMSpaceElem.smul (t k) (c k))
    rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
         (amSpaceBL X φ).toRealVecSpace.add_zero] at this
  have hspec_le : ∀ k,
      let ck_compl := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (c k))
      have hck0 : AMSpaceElem.le AMSpaceElem.zero ck_compl := by
        have := (amSpaceBL X φ).add_le_add_right (hc_comp k).2.1 ((amSpaceBL X φ).neg (c k))
        rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
      AMSpaceElem.le (bandProj ck_compl hck0 n) (AMSpaceElem.smul (t k) ck_compl) := by
    intro k
    dsimp only
    let ck_compl := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (c k))
    have hck0 : AMSpaceElem.le AMSpaceElem.zero ck_compl := by
      have := (amSpaceBL X φ).add_le_add_right (hc_comp k).2.1 ((amSpaceBL X φ).neg (c k))
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    let m := AMSpaceElem.add n (AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit))
    have hsum := comp_add_compl_proj (c k) (hc_comp k) m
    have hproj_eq : bandProj (c k) (hc_comp k).1 m = bandProj (u k) (hu0 k) m :=
      bandProj_eq_of_unit_eq (c k) (u k) (hc_comp k).1 (hu0 k) (bandProj_comp_eq (c k) (hc_comp k)) m
    have hdisj : (amSpaceBL X φ).inf ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m) = AMSpaceElem.zero := by
      have h1 := (amSpaceBL X φ).sup_add_inf ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m)
      have hsup : (amSpaceBL X φ).sup ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).negPart m) = (amSpaceBL X φ).abs m := by
        apply (amSpaceBL X φ).le_antisymm
        · apply (amSpaceBL X φ).sup_le
          · exact (amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).abs_nonneg m)
          · exact (amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_right _ _) ((amSpaceBL X φ).abs_nonneg m)
        · exact (amSpaceBL X φ).sup_le
            ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).le_sup_left _ _))
            ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).le_sup_right _ _))
      rw [hsup, (amSpaceBL X φ).posPart_add_negPart] at h1
      have h2 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).neg ((amSpaceBL X φ).abs m)) w) h1
      rwa [← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).zero_add] at h2
    have hpm : bandProj (u k) (hu0 k) m = u k := by
      have hm := (amSpaceBL X φ).posPart_sub_negPart m
      have hneg : bandProj (u k) (hu0 k) (AMSpaceElem.neg ((amSpaceBL X φ).negPart m)) =
          AMSpaceElem.neg (bandProj (u k) (hu0 k) ((amSpaceBL X φ).negPart m)) := by
        have hsm : AMSpaceElem.neg ((amSpaceBL X φ).negPart m) = AMSpaceElem.smul (-1) ((amSpaceBL X φ).negPart m) :=
          (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
        rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
      have h1 := congrArg (bandProj (u k) (hu0 k)) hm
      rw [← h1]
      change bandProj (u k) (hu0 k) (AMSpaceElem.add (u k) (AMSpaceElem.neg ((amSpaceBL X φ).negPart m))) = u k
      have hdisj0 : bandProj (u k) (hu0 k) ((amSpaceBL X φ).negPart m) = AMSpaceElem.zero :=
        bandProj_of_disjoint (u k) (hu0 k) ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero) hdisj
      rw [bandProj_add, hneg, bandProj_self, hdisj0]
      change (amSpaceBL X φ).add (u k) ((amSpaceBL X φ).neg (amSpaceBL X φ).zero) = u k
      rw [(amSpaceBL X φ).neg_zero, (amSpaceBL X φ).toRealVecSpace.add_zero]
    rw [hproj_eq, hpm] at hsum
    have hcompl_eq : bandProj ck_compl hck0 m = AMSpaceElem.neg ((amSpaceBL X φ).negPart m) := by
      have h1 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).neg (u k)) w) hsum
      rw [← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).zero_add] at h1
      rw [h1]
      have hm := (amSpaceBL X φ).posPart_sub_negPart m
      have h2 := congrArg (fun w => (amSpaceBL X φ).add ((amSpaceBL X φ).neg (u k)) w) hm
      change (amSpaceBL X φ).add ((amSpaceBL X φ).neg (u k)) ((amSpaceBL X φ).add (u k) ((amSpaceBL X φ).neg ((amSpaceBL X φ).negPart m))) = _ at h2
      rw [← (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg, (amSpaceBL X φ).zero_add] at h2
      exact h2.symm
    have hle0 : AMSpaceElem.le (bandProj ck_compl hck0 m) AMSpaceElem.zero := by
      rw [hcompl_eq]
      have := (amSpaceBL X φ).neg_le_neg ((amSpaceBL X φ).le_sup_right ((amSpaceBL X φ).neg m) AMSpaceElem.zero)
      rwa [(amSpaceBL X φ).neg_zero] at this
    have hck_comp : IsComp ck_compl := by
      refine ⟨hck0, ?_, ?_⟩
      · have hnc : AMSpaceElem.le ((amSpaceBL X φ).neg (c k)) AMSpaceElem.zero := by
          have := (amSpaceBL X φ).neg_le_neg (hc_comp k).1; rwa [(amSpaceBL X φ).neg_zero] at this
        have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
        rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
      · have hemd : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ck_compl) = c k := by
          change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg (c k)))) = c k
          rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg, ← (amSpaceBL X φ).add_assoc,
              (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).zero_add]
        rw [hemd]
        have hcomm : (amSpaceBL X φ).inf ck_compl (c k) = (amSpaceBL X φ).inf (c k) ck_compl :=
          (amSpaceBL X φ).le_antisymm
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        rw [hcomm]; exact (hc_comp k).2.2
    have hneg_t : bandProj ck_compl hck0 (AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit)) =
        AMSpaceElem.neg (AMSpaceElem.smul (t k) ck_compl) := by
      have hsm : AMSpaceElem.neg (AMSpaceElem.smul (t k) AMSpaceElem.unit) =
          AMSpaceElem.smul (-1) (AMSpaceElem.smul (t k) AMSpaceElem.unit) :=
        (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
      rw [hsm, bandProj_smul, bandProj_smul, bandProj_comp_eq ck_compl hck_comp]
      exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
    dsimp only [m] at hle0
    rw [bandProj_add, hneg_t] at hle0
    have := (amSpaceBL X φ).add_le_add_right hle0 (AMSpaceElem.smul (t k) ck_compl)
    rwa [(amSpaceBL X φ).zero_add, (amSpaceBL X φ).add_assoc, (amSpaceBL X φ).add_left_neg,
         (amSpaceBL X φ).toRealVecSpace.add_zero] at this
  have he0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.unit (X := X) (φ := φ)) :=
    fun x hx => φ.map_nonneg hx
  -- Monotonicity: c (k + 1) ≤ c k
  have hc_anti : ∀ k, AMSpaceElem.le (c (k + 1)) (c k) := fun k => by
    have ht_le : t k ≤ t (k + 1) := by
      dsimp only [t]; rw [Real.ofNat_succ, Real.right_distrib, Real.one_mul, ← Real.add_assoc]
      have := Real.add_le_add_left heps.1 (-(Real.ofNat R) + Real.ofNat k * eps)
      rwa [Real.add_zero] at this
    have hu_le : AMSpaceElem.le (u (k + 1)) (u k) := by
      apply (amSpaceBL X φ).sup_le _ ((amSpaceBL X φ).le_sup_right _ _)
      apply (amSpaceBL X φ).le_trans _ ((amSpaceBL X φ).le_sup_left _ _)
      apply (amSpaceBL X φ).add_le_add_left
      apply (amSpaceBL X φ).neg_le_neg
      intro x hx
      exact Real.mul_le_mul_of_nonneg_right ht_le (φ.map_nonneg hx)
    dsimp only [c]
    rw [bandProj_of_nonneg _ _ he0, bandProj_of_nonneg _ _ he0]
    apply bandProjPos_le; intro m
    have hm_nn : (0 : Real) ≤ Real.ofNat m := by
      rcases Nat.eq_zero_or_pos m with rfl | hmp
      · exact Real.le_refl 0
      · exact (Real.ofNat_pos hmp).1
    exact (amSpaceBL X φ).le_trans
      ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _)
        ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _)
          ((amSpaceBL X φ).smul_le_smul_of_nonneg hm_nn hu_le)))
      (le_bandProjPos (u k) (hu0 k) AMSpaceElem.unit m)
  -- Boundary conditions: c 0 = e and c K = 0
  have hc0 : c 0 = AMSpaceElem.unit := by
    apply (amSpaceBL X φ).le_antisymm (hc_comp 0).2.1
    have hdelta : 0 < Real.ofNat R - AMSpaceElem.amNorm n := by
      have := Real.add_lt_add_right hR (-AMSpaceElem.amNorm n); rwa [Real.add_right_neg] at this
    have hu0_ge : AMSpaceElem.le (AMSpaceElem.smul (Real.ofNat R - AMSpaceElem.amNorm n) AMSpaceElem.unit) (u 0) := by
      apply (amSpaceBL X φ).le_trans _ ((amSpaceBL X φ).le_sup_left _ _)
      have ht0 : t 0 = -(Real.ofNat R) := by
        change -(Real.ofNat R) + 0 * eps = -(Real.ofNat R)
        rw [Real.zero_mul, Real.add_zero]
      intro x hx
      show (Real.ofNat R - AMSpaceElem.amNorm n) * φ.toFun x ≤ n.toFun x + -(t 0 * φ.toFun x)
      rw [ht0, Real.neg_mul, Real.neg_neg, Real.sub_eq_add_neg, Real.right_distrib, Real.neg_mul, Real.add_comm]
      exact Real.add_le_add_right (Real.abs_le.mp (AMSpaceElem.abs_le_amNorm n hx)).1 _
    rcases Real.exists_nat_gt (Real.inv (Real.ofNat R - AMSpaceElem.amNorm n)) with ⟨M, hM⟩
    have he_le : AMSpaceElem.le AMSpaceElem.unit ((amSpaceBL X φ).smul (Real.ofNat M) (u 0)) := by
      have hM_nn : (0 : Real) ≤ Real.ofNat M := by
        rcases Nat.eq_zero_or_pos M with rfl | hMp
        · exact Real.le_refl 0
        · exact (Real.ofNat_pos hMp).1
      have h1 := (amSpaceBL X φ).smul_le_smul_of_nonneg hM_nn hu0_ge
      rw [← (amSpaceBL X φ).mul_smul] at h1
      have hscal : 1 ≤ Real.ofNat M * (Real.ofNat R - AMSpaceElem.amNorm n) := by
        have := Real.mul_le_mul_of_nonneg_right hM.1 hdelta.1
        rwa [Real.mul_comm (Real.inv _), Real.mul_inv_cancel (Ne.symm hdelta.2)] at this
      have h2 : AMSpaceElem.le AMSpaceElem.unit (AMSpaceElem.smul (Real.ofNat M * (Real.ofNat R - AMSpaceElem.amNorm n)) AMSpaceElem.unit) :=
        fun x hx => by
          show φ.toFun x ≤ Real.ofNat M * (Real.ofNat R - AMSpaceElem.amNorm n) * φ.toFun x
          have := Real.mul_le_mul_of_nonneg_right hscal (φ.map_nonneg hx)
          rwa [Real.one_mul] at this
      exact (amSpaceBL X φ).le_trans h2 h1
    dsimp only [c]
    rw [bandProj_of_nonneg _ _ he0]
    have hstep := le_bandProjPos (u 0) (hu0 0) AMSpaceElem.unit M
    have heq' : (amSpaceBL X φ).inf AMSpaceElem.unit ((amSpaceBL X φ).smul (Real.ofNat M) (u 0)) = AMSpaceElem.unit :=
      (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) he_le)
    rwa [heq'] at hstep
  have hcK : c K = AMSpaceElem.zero := by
    have htK : AMSpaceElem.amNorm n ≤ t K := by
      have h1 := Real.mul_lt_mul_of_pos_right hK heps
      rw [Real.mul_assoc, Real.mul_comm (Real.inv eps) eps, Real.mul_inv_cancel (Ne.symm heps.2), Real.mul_one] at h1
      have h2 := Real.add_lt_add_left h1 (-(Real.ofNat R))
      rw [← Real.add_assoc, Real.add_left_neg, Real.zero_add] at h2
      exact (Real.lt_trans hR h2).1
    have huK : u K = AMSpaceElem.zero := by
      apply (amSpaceBL X φ).le_antisymm _ (hu0 K)
      apply (amSpaceBL X φ).sup_le _ ((amSpaceBL X φ).le_refl _)
      intro x hx
      show n.toFun x + -(t K * φ.toFun x) ≤ 0
      have h1 := Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm n hx)
      have h2 := Real.mul_le_mul_of_nonneg_right htK (φ.map_nonneg hx)
      have := Real.add_le_add_right (Real.le_trans h1 h2) (-(t K * φ.toFun x))
      rwa [Real.add_right_neg] at this
    dsimp only [c]
    have hnn := bandProj_nonneg (u K) (hu0 K) he0
    rw [bandProj_of_nonneg _ _ he0] at hnn ⊢
    apply (amSpaceBL X φ).le_antisymm _ hnn
    apply bandProjPos_le; intro m
    rw [huK, (amSpaceBL X φ).toRealVecSpace.smul_zero]
    exact (amSpaceBL X φ).inf_le_right _ _
  -- Build list ds = [c 0 - c 1, c 1 - c 2, ..., c (K-1) - c K]
  let mkList : Nat → List (AMSpaceElem X φ) := fun m =>
    Nat.rec [] (fun k acc => AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) :: acc) m
  have hsum_mk : ∀ m, sumAM (mkList m) = AMSpaceElem.add (c 0) (AMSpaceElem.neg (c m)) := by
    intro m
    induction m with
    | zero =>
      change AMSpaceElem.zero = AMSpaceElem.add (c 0) (AMSpaceElem.neg (c 0))
      exact ((amSpaceBL X φ).toRealVecSpace.add_right_neg (c 0)).symm
    | succ k ih =>
      change AMSpaceElem.add (AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1)))) (sumAM (mkList k)) =
             AMSpaceElem.add (c 0) (AMSpaceElem.neg (c (k + 1)))
      rw [ih]
      apply AMSpaceElem.ext; intro x
      change (c k).toFun x + -((c (k + 1)).toFun x) + ((c 0).toFun x + -((c k).toFun x)) =
             (c 0).toFun x + -((c (k + 1)).toFun x)
      rw [Real.add_comm ((c k).toFun x + -((c (k + 1)).toFun x)),
          Real.add_assoc ((c 0).toFun x), ← Real.add_assoc (-((c k).toFun x)),
          Real.add_left_neg, Real.zero_add]
  have hmem_mk : ∀ m d, d ∈ mkList m → ∃ k, k < m ∧ d = AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) := by
    intro m
    induction m with
    | zero => intro d hd; cases hd
    | succ k ih =>
      intro d hd
      cases hd with
      | head => exact ⟨k, Nat.lt_succ_self k, rfl⟩
      | tail _ htl =>
        rcases ih d htl with ⟨j, hj, rfl⟩
        exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), rfl⟩
  refine ⟨mkList K, ?_, ?_, ?_⟩
  · intro d hd
    rcases hmem_mk K d hd with ⟨k, _, rfl⟩
    exact comp_sub_isComp (hc_comp k) (hc_comp (k + 1)) (hc_anti k)
  · rw [hsum_mk K, hc0, hcK]
    change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg (amSpaceBL X φ).zero) = AMSpaceElem.unit
    rw [(amSpaceBL X φ).neg_zero, (amSpaceBL X φ).toRealVecSpace.add_zero]
  · intro d hd
    rcases hmem_mk K d hd with ⟨k, _, rfl⟩
    have hd_comp := comp_sub_isComp (hc_comp k) (hc_comp (k + 1)) (hc_anti k)
    refine ⟨hd_comp, t k, ?_, ?_⟩
    · -- d = c k ∧ (e - c (k+1)) ⇒ P_d(n) = P_{e - c (k+1)}(P_{c k}(n)) ≥ t k • P_{e - c (k+1)}(c k) = t k • d!
      let compl := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (c (k + 1)))
      have hcompl0 : AMSpaceElem.le AMSpaceElem.zero compl := by
        have := (amSpaceBL X φ).add_le_add_right (hc_comp (k + 1)).2.1 ((amSpaceBL X φ).neg (c (k + 1)))
        rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
      have hcompl_comp : IsComp compl := by
        refine ⟨hcompl0, ?_, ?_⟩
        · have hnc : AMSpaceElem.le ((amSpaceBL X φ).neg (c (k + 1))) AMSpaceElem.zero := by
            have := (amSpaceBL X φ).neg_le_neg (hc_comp (k + 1)).1; rwa [(amSpaceBL X φ).neg_zero] at this
          have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
          rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
        · have hemd : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg compl) = c (k + 1) := by
            change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg (c (k + 1))))) = c (k + 1)
            rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg, ← (amSpaceBL X φ).add_assoc,
                (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).zero_add]
          rw [hemd]
          have hcomm : (amSpaceBL X φ).inf compl (c (k + 1)) = (amSpaceBL X φ).inf (c (k + 1)) compl :=
            (amSpaceBL X φ).le_antisymm
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          rw [hcomm]; exact (hc_comp (k + 1)).2.2
      have hd_eq : AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) = (amSpaceBL X φ).inf compl (c k) := by
        have hpc1 : bandProj (c (k + 1)) (hc_comp (k + 1)).1 (c k) = c (k + 1) := by
          apply (amSpaceBL X φ).le_antisymm
          · have := bandProj_mono (c (k + 1)) (hc_comp (k + 1)).1 (hc_comp k).2.1
            rwa [bandProj_comp_eq _ (hc_comp (k + 1))] at this
          · have := bandProj_mono (c (k + 1)) (hc_comp (k + 1)).1 (hc_anti k)
            rwa [bandProj_self] at this
        have hsum := comp_add_compl_proj (c (k + 1)) (hc_comp (k + 1)) (c k)
        change AMSpaceElem.add (bandProj (c (k + 1)) (hc_comp (k + 1)).1 (c k)) (bandProj compl hcompl0 (c k)) = c k at hsum
        rw [hpc1] at hsum
        have hpd : bandProj compl hcompl0 (c k) = AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) := by
          have h := congrArg (fun w => (amSpaceBL X φ).add w ((amSpaceBL X φ).neg (c (k + 1)))) hsum
          change (amSpaceBL X φ).add ((amSpaceBL X φ).add (c (k + 1)) (bandProj compl hcompl0 (c k))) ((amSpaceBL X φ).neg (c (k + 1))) =
            (amSpaceBL X φ).add (c k) ((amSpaceBL X φ).neg (c (k + 1))) at h
          rw [(amSpaceBL X φ).add_comm (c (k + 1)), (amSpaceBL X φ).add_assoc,
              (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero] at h
          exact h
        have hinf : (amSpaceBL X φ).inf compl (c k) = bandProj compl hcompl0 (c k) := by
          apply (amSpaceBL X φ).le_antisymm
          · have h0 := (amSpaceBL X φ).le_inf hcompl0 (hc_comp k).1
            have hfix : bandProj compl hcompl0 ((amSpaceBL X φ).inf compl (c k)) = (amSpaceBL X φ).inf compl (c k) := by
              apply (amSpaceBL X φ).le_antisymm (bandProj_le_self compl hcompl0 h0)
              rw [bandProj_of_nonneg compl hcompl0 h0]
              have h1 := le_bandProjPos compl hcompl0 ((amSpaceBL X φ).inf compl (c k)) 1
              have h1eq : (amSpaceBL X φ).inf ((amSpaceBL X φ).inf compl (c k)) ((amSpaceBL X φ).smul (Real.ofNat 1) compl) =
                  (amSpaceBL X φ).inf compl (c k) := by
                change (amSpaceBL X φ).inf _ ((amSpaceBL X φ).smul 1 compl) = _
                rw [(amSpaceBL X φ).one_smul]
                exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
                  ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).inf_le_left _ _))
              rwa [h1eq] at h1
            rw [← hfix]; exact bandProj_mono compl hcompl0 ((amSpaceBL X φ).inf_le_right _ _)
          · apply (amSpaceBL X φ).le_inf _ (bandProj_le_self compl hcompl0 (hc_comp k).1)
            have := bandProj_mono compl hcompl0 (hc_comp k).2.1
            rwa [bandProj_comp_eq compl hcompl_comp] at this
        rw [hinf, hpd]
      have hproj_d : bandProj (AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1)))) hd_comp.1 n =
          bandProj compl hcompl0 (bandProj (c k) (hc_comp k).1 n) := by
        rw [← bandProj_comp_comp hcompl_comp (hc_comp k) n]
        exact bandProj_eq_of_unit_eq _ _ _ _
          (by rw [bandProj_comp_eq _ hd_comp, bandProj_comp_eq _ (comp_inf_isComp hcompl_comp (hc_comp k)), hd_eq]) n
      rw [hproj_d]
      have h1 := bandProj_mono compl hcompl0 (hspec_ge k)
      rw [bandProj_smul] at h1
      have h2 : bandProj compl hcompl0 (c k) = AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) := by
        have := bandProj_comp_comp hcompl_comp (hc_comp k) AMSpaceElem.unit
        rw [bandProj_comp_eq (c k) (hc_comp k), bandProj_comp_eq _ (comp_inf_isComp hcompl_comp (hc_comp k))] at this
        rw [← this, ← hd_eq]
      rwa [h2] at h1
    · -- Symmetrically: P_d(n) = P_{c k}(P_{e - c (k+1)}(n)) ≤ t (k+1) • d = (t k + eps) • d!
      let compl := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (c (k + 1)))
      have hcompl0 : AMSpaceElem.le AMSpaceElem.zero compl := by
        have := (amSpaceBL X φ).add_le_add_right (hc_comp (k + 1)).2.1 ((amSpaceBL X φ).neg (c (k + 1)))
        rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
      have hcompl_comp : IsComp compl := by
        refine ⟨hcompl0, ?_, ?_⟩
        · have hnc : AMSpaceElem.le ((amSpaceBL X φ).neg (c (k + 1))) AMSpaceElem.zero := by
            have := (amSpaceBL X φ).neg_le_neg (hc_comp (k + 1)).1; rwa [(amSpaceBL X φ).neg_zero] at this
          have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
          rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
        · have hemd : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg compl) = c (k + 1) := by
            change (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg (c (k + 1))))) = c (k + 1)
            rw [(amSpaceBL X φ).neg_add, (amSpaceBL X φ).neg_neg, ← (amSpaceBL X φ).add_assoc,
                (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).zero_add]
          rw [hemd]
          have hcomm : (amSpaceBL X φ).inf compl (c (k + 1)) = (amSpaceBL X φ).inf (c (k + 1)) compl :=
            (amSpaceBL X φ).le_antisymm
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          rw [hcomm]; exact (hc_comp (k + 1)).2.2
      have hd_eq : AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) = (amSpaceBL X φ).inf (c k) compl := by
        have hpc1 : bandProj (c (k + 1)) (hc_comp (k + 1)).1 (c k) = c (k + 1) := by
          apply (amSpaceBL X φ).le_antisymm
          · have := bandProj_mono (c (k + 1)) (hc_comp (k + 1)).1 (hc_comp k).2.1
            rwa [bandProj_comp_eq _ (hc_comp (k + 1))] at this
          · have := bandProj_mono (c (k + 1)) (hc_comp (k + 1)).1 (hc_anti k)
            rwa [bandProj_self] at this
        have hsum := comp_add_compl_proj (c (k + 1)) (hc_comp (k + 1)) (c k)
        change AMSpaceElem.add (bandProj (c (k + 1)) (hc_comp (k + 1)).1 (c k)) (bandProj compl hcompl0 (c k)) = c k at hsum
        rw [hpc1] at hsum
        have hpd : bandProj compl hcompl0 (c k) = AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) := by
          have h := congrArg (fun w => (amSpaceBL X φ).add w ((amSpaceBL X φ).neg (c (k + 1)))) hsum
          change (amSpaceBL X φ).add ((amSpaceBL X φ).add (c (k + 1)) (bandProj compl hcompl0 (c k))) ((amSpaceBL X φ).neg (c (k + 1))) =
            (amSpaceBL X φ).add (c k) ((amSpaceBL X φ).neg (c (k + 1))) at h
          rw [(amSpaceBL X φ).add_comm (c (k + 1)), (amSpaceBL X φ).add_assoc,
              (amSpaceBL X φ).toRealVecSpace.add_right_neg, (amSpaceBL X φ).toRealVecSpace.add_zero] at h
          exact h
        have hinf : (amSpaceBL X φ).inf (c k) compl = bandProj compl hcompl0 (c k) := by
          apply (amSpaceBL X φ).le_antisymm
          · have h0 := (amSpaceBL X φ).le_inf (hc_comp k).1 hcompl0
            have hfix : bandProj compl hcompl0 ((amSpaceBL X φ).inf (c k) compl) = (amSpaceBL X φ).inf (c k) compl := by
              apply (amSpaceBL X φ).le_antisymm (bandProj_le_self compl hcompl0 h0)
              rw [bandProj_of_nonneg compl hcompl0 h0]
              have h1 := le_bandProjPos compl hcompl0 ((amSpaceBL X φ).inf (c k) compl) 1
              have h1eq : (amSpaceBL X φ).inf ((amSpaceBL X φ).inf (c k) compl) ((amSpaceBL X φ).smul (Real.ofNat 1) compl) =
                  (amSpaceBL X φ).inf (c k) compl := by
                change (amSpaceBL X φ).inf _ ((amSpaceBL X φ).smul 1 compl) = _
                rw [(amSpaceBL X φ).one_smul]
                exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
                  ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).inf_le_right _ _))
              rwa [h1eq] at h1
            rw [← hfix]; exact bandProj_mono compl hcompl0 ((amSpaceBL X φ).inf_le_left _ _)
          · apply (amSpaceBL X φ).le_inf (bandProj_le_self compl hcompl0 (hc_comp k).1)
            have := bandProj_mono compl hcompl0 (hc_comp k).2.1
            rwa [bandProj_comp_eq compl hcompl_comp] at this
        rw [hinf, hpd]
      have hproj_d : bandProj (AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1)))) hd_comp.1 n =
          bandProj (c k) (hc_comp k).1 (bandProj compl hcompl0 n) := by
        rw [← bandProj_comp_comp (hc_comp k) hcompl_comp n]
        exact bandProj_eq_of_unit_eq _ _ _ _
          (by rw [bandProj_comp_eq _ hd_comp, bandProj_comp_eq _ (comp_inf_isComp (hc_comp k) hcompl_comp), hd_eq]) n
      rw [hproj_d]
      have h1 := bandProj_mono (c k) (hc_comp k).1 (hspec_le (k + 1))
      rw [bandProj_smul] at h1
      have h2 : bandProj (c k) (hc_comp k).1 compl = AMSpaceElem.add (c k) (AMSpaceElem.neg (c (k + 1))) := by
        have := bandProj_comp_comp (hc_comp k) hcompl_comp AMSpaceElem.unit
        rw [bandProj_comp_eq compl hcompl_comp, bandProj_comp_eq _ (comp_inf_isComp (hc_comp k) hcompl_comp)] at this
        rw [← this, ← hd_eq]
      have htk : t (k + 1) = t k + eps := by
        dsimp only [t]; rw [Real.ofNat_succ, Real.right_distrib, Real.one_mul, ← Real.add_assoc]
      rwa [h2, htk] at h1

-- Full Freudenthal Spectral Approximation for any finite list of elements in M_φ
theorem freudenthal_approx (ns : List (AMSpaceElem X φ)) {eps : Real} (heps : 0 < eps) :
    ∃ cs : List (AMSpaceElem X φ),
      (∀ c, c ∈ cs → IsComp c) ∧
      sumAM cs = AMSpaceElem.unit ∧
      (∀ c, c ∈ cs → ∃ hc : IsComp c, ∀ n, n ∈ ns →
        ∃ t : Real,
          AMSpaceElem.le (AMSpaceElem.smul t c) (bandProj c hc.1 n) ∧
          AMSpaceElem.le (bandProj c hc.1 n) (AMSpaceElem.smul (t + eps) c)) := by
  induction ns with
  | nil =>
    refine ⟨[AMSpaceElem.unit], ?_, ?_, ?_⟩
    · intro c hc; cases hc with | head => exact unit_isComp | tail _ h => cases h
    · exact (amSpaceBL X φ).toRealVecSpace.add_zero AMSpaceElem.unit
    · intro c hc; cases hc with
      | head => exact ⟨unit_isComp, fun _ hn => by cases hn⟩
      | tail _ h => cases h
  | cons n rest ih =>
    rcases ih with ⟨cs, hcs_comp, hcs_sum, hcs_approx⟩
    rcases freudenthal_single n heps with ⟨ds, hds_comp, hds_sum, hds_approx⟩
    -- Refine cs by ds: flatMap c ↦ ds.map (fun d => c ∧ d)
    let refined := cs.flatMap (fun c => ds.map (fun d => (amSpaceBL X φ).inf c d))
    have hsum_ref : sumAM refined = AMSpaceElem.unit := by
      have hflat : ∀ l : List (AMSpaceElem X φ), (∀ c, c ∈ l → IsComp c) →
          sumAM (l.flatMap (fun c => ds.map (fun d => (amSpaceBL X φ).inf c d))) = sumAM l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons c tl ih_l =>
          have hc : IsComp c := hl c (List.Mem.head tl)
          change sumAM (ds.map (fun d => (amSpaceBL X φ).inf c d) ++
            tl.flatMap (fun c' => ds.map (fun d => (amSpaceBL X φ).inf c' d))) =
            AMSpaceElem.add c (sumAM tl)
          rw [sumAM_append, ih_l (fun c' hc' => hl c' (List.Mem.tail c hc'))]
          congr 1
          -- Show sumAM (ds.map (c ∧ ·)) = c!
          have hmap_eq : ds.map (fun d => (amSpaceBL X φ).inf c d) = ds.map (bandProj c hc.1) := by
            have hpoint : ∀ d, d ∈ ds → (amSpaceBL X φ).inf c d = bandProj c hc.1 d := fun d hd => by
              have hd_c := hds_comp d hd
              have := bandProj_comp_comp hc hd_c AMSpaceElem.unit
              rw [bandProj_comp_eq d hd_c, bandProj_comp_eq _ (comp_inf_isComp hc hd_c)] at this
              exact this
            have hmap_aux : ∀ (l' : List (AMSpaceElem X φ)),
                (∀ d, d ∈ l' → (amSpaceBL X φ).inf c d = bandProj c hc.1 d) →
                l'.map (fun d => (amSpaceBL X φ).inf c d) = l'.map (bandProj c hc.1) := by
              intro l' hl'
              induction l' with
              | nil => rfl
              | cons d dtl ih_d =>
                simp only [List.map]
                rw [hl' d (List.Mem.head dtl),
                    ih_d (fun y hy => hl' y (List.Mem.tail d hy))]
            exact hmap_aux ds hpoint
          rw [hmap_eq, ← bandProj_sumAM c hc.1 ds, hds_sum, bandProj_comp_eq c hc]
      rw [hflat cs hcs_comp, hcs_sum]
    have hmem_ref : ∀ w, w ∈ refined → ∃ c d, c ∈ cs ∧ d ∈ ds ∧ w = (amSpaceBL X φ).inf c d := by
      intro w hw
      rcases List.mem_flatMap.mp hw with ⟨c, hc, hw'⟩
      rcases List.mem_map.mp hw' with ⟨d, hd, rfl⟩
      exact ⟨c, d, hc, hd, rfl⟩
    refine ⟨refined, ?_, hsum_ref, ?_⟩
    · intro w hw
      rcases hmem_ref w hw with ⟨c, d, hc, hd, rfl⟩
      exact comp_inf_isComp (hcs_comp c hc) (hds_comp d hd)
    · intro w hw
      rcases hmem_ref w hw with ⟨c, d, hc_mem, hd_mem, rfl⟩
      have hc := hcs_comp c hc_mem
      have hd := hds_comp d hd_mem
      have hcd := comp_inf_isComp hc hd
      refine ⟨hcd, fun m hm => ?_⟩
      cases hm with
      | head =>
        rcases hds_approx d hd_mem with ⟨hd', t, hlow, hhigh⟩
        refine ⟨t, ?_, ?_⟩
        · rw [bandProj_comp_comp hc hd n]
          have h1 := bandProj_mono c hc.1 hlow
          rw [bandProj_smul] at h1
          have hcd_eq : bandProj c hc.1 d = (amSpaceBL X φ).inf c d := by
            have := bandProj_comp_comp hc hd AMSpaceElem.unit
            rw [bandProj_comp_eq d hd, bandProj_comp_eq _ hcd] at this; exact this.symm
          rwa [hcd_eq] at h1
        · rw [bandProj_comp_comp hc hd n]
          have h1 := bandProj_mono c hc.1 hhigh
          rw [bandProj_smul] at h1
          have hcd_eq : bandProj c hc.1 d = (amSpaceBL X φ).inf c d := by
            have := bandProj_comp_comp hc hd AMSpaceElem.unit
            rw [bandProj_comp_eq d hd, bandProj_comp_eq _ hcd] at this; exact this.symm
          rwa [hcd_eq] at h1
      | tail _ hm_rest =>
        rcases hcs_approx c hc_mem with ⟨hc', hrest⟩
        rcases hrest m hm_rest with ⟨t, hlow, hhigh⟩
        have hcomm : (amSpaceBL X φ).inf c d = (amSpaceBL X φ).inf d c :=
          (amSpaceBL X φ).le_antisymm
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        have hproj_swap : bandProj ((amSpaceBL X φ).inf c d) hcd.1 m =
            bandProj d hd.1 (bandProj c hc.1 m) := by
          rw [← bandProj_comp_comp hd hc m]
          exact bandProj_eq_of_unit_eq _ _ _ _
            (by rw [bandProj_comp_eq _ hcd, bandProj_comp_eq _ (comp_inf_isComp hd hc), hcomm]) m
        have hdc_eq : bandProj d hd.1 c = (amSpaceBL X φ).inf c d := by
          have := bandProj_comp_comp hd hc AMSpaceElem.unit
          rw [bandProj_comp_eq c hc, bandProj_comp_eq _ (comp_inf_isComp hd hc)] at this
          rw [← this, hcomm]
        refine ⟨t, ?_, ?_⟩
        · rw [hproj_swap]
          have h1 := bandProj_mono d hd.1 hlow
          rw [bandProj_smul, hdc_eq] at h1; exact h1
        · rw [hproj_swap]
          have h1 := bandProj_mono d hd.1 hhigh
          rw [bandProj_smul, hdc_eq] at h1; exact h1

end BandProjAndFreudenthal

-- ============================================================================
-- SECTION 7C: THE DUAL AL-SPACE M_φ^*, EVALUATION EMBEDDING, AND LOTZ'S THEOREM
-- ============================================================================

section DualALSpace

universe u

private theorem Real.abs_zero' : Real.abs 0 = 0 := Real.abs_of_nonneg (Real.le_refl 0)

private theorem Real.add_nonneg' {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := Real.add_le_add ha hb; rwa [Real.add_zero] at this

private theorem Real.abs_eq_zero' {a : Real} : Real.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle : Real.abs a ≤ 0 := h ▸ Real.le_refl 0
    rw [Real.abs_le, Real.neg_zero] at hle
    exact Real.le_antisymm hle.2 hle.1
  · intro h; rw [h]; exact Real.abs_zero'

private theorem Real.abs_pos_of_ne_zero' {a : Real} (ha : a ≠ 0) : 0 < Real.abs a :=
  ⟨Real.abs_nonneg a, fun h => ha (Real.abs_eq_zero'.mp h.symm)⟩

private theorem Real.add_pos_of_nonneg_of_pos' {a b : Real} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : b ≤ a + b := by have := Real.add_le_add_right ha b; rwa [Real.zero_add] at this
  exact Real.lt_of_lt_of_le hb h1

private theorem Real.two_eq_one_add_one' : (2 : Real) = 1 + 1 := by
  have h1 := Real.ofNat_succ 1
  exact h1

private theorem Real.zero_lt_two' : (0 : Real) < 2 := by
  rw [Real.two_eq_one_add_one']
  exact Real.add_pos_of_nonneg_of_pos' Real.zero_lt_one.1 Real.zero_lt_one

private theorem Real.zero_le_one' : (0 : Real) ≤ 1 := Real.zero_lt_one.1

private theorem Real.neg_lt_zero' {a : Real} (ha : 0 < a) : -a < 0 := by
  have := Real.neg_lt_neg ha; rwa [Real.neg_zero] at this

private theorem Real.neg_pos' {a : Real} (ha : a < 0) : 0 < -a := by
  have := Real.neg_lt_neg ha; rwa [Real.neg_zero] at this

private theorem amNorm_zero' {X : BanachLattice.{u}} {φ : PosNormFunc X} :
    (AMSpaceElem.zero (X := X) (φ := φ)).amNorm = 0 :=
  (amSpaceBL X φ).norm_zero

private theorem le_amNorm_smul_unit' {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (m : AMSpaceElem X φ) : AMSpaceElem.le m (AMSpaceElem.smul m.amNorm AMSpaceElem.unit) := by
  intro x hx
  exact Real.le_trans (Real.le_abs_self _) (AMSpaceElem.abs_le_amNorm m hx)

variable {X : BanachLattice.{u}} {φ : PosNormFunc X}

-- Bounded linear functionals on the AM-space M_φ (canonically L_1(φ)^{**})
structure DualALElem (X : BanachLattice.{u}) (φ : PosNormFunc X) where
  val : AMSpaceElem X φ → Real
  map_add : ∀ m1 m2, val (AMSpaceElem.add m1 m2) = val m1 + val m2
  map_smul : ∀ (a : Real) (m : AMSpaceElem X φ), val (AMSpaceElem.smul a m) = a * val m
  bounded : ∃ C : Real, 0 ≤ C ∧ ∀ m : AMSpaceElem X φ, Real.abs (val m) ≤ C * m.amNorm

namespace DualALElem

theorem ext {f g : DualALElem X φ} (h : ∀ m, f.val m = g.val m) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

theorem map_zero (f : DualALElem X φ) : f.val AMSpaceElem.zero = 0 := by
  have h := f.map_smul 0 AMSpaceElem.zero
  have h0 : AMSpaceElem.smul 0 AMSpaceElem.zero = AMSpaceElem.zero :=
    (amSpaceBL X φ).toRealVecSpace.zero_smul AMSpaceElem.zero
  rw [h0, Real.zero_mul] at h; exact h

theorem map_neg (f : DualALElem X φ) (m : AMSpaceElem X φ) :
    f.val (AMSpaceElem.neg m) = -f.val m := by
  have h1 : AMSpaceElem.neg m = AMSpaceElem.smul (-1) m :=
    (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m
  rw [h1, f.map_smul, Real.neg_mul, Real.one_mul]

def zero : DualALElem X φ where
  val _ := 0
  map_add _ _ := (Real.add_zero 0).symm
  map_smul a _ := (Real.mul_zero a).symm
  bounded := ⟨0, Real.le_refl 0, fun m => by
    rw [Real.abs_zero', Real.zero_mul]; exact Real.le_refl 0⟩

def add (f g : DualALElem X φ) : DualALElem X φ where
  val m := f.val m + g.val m
  map_add m1 m2 := by
    rw [f.map_add, g.map_add]
    calc (f.val m1 + f.val m2) + (g.val m1 + g.val m2)
        = f.val m1 + (f.val m2 + (g.val m1 + g.val m2)) := Real.add_assoc _ _ _
      _ = f.val m1 + (g.val m1 + (f.val m2 + g.val m2)) := by
          congr 1; rw [← Real.add_assoc (f.val m2), Real.add_comm (f.val m2) (g.val m1), Real.add_assoc (g.val m1)]
      _ = (f.val m1 + g.val m1) + (f.val m2 + g.val m2) := (Real.add_assoc _ _ _).symm
  map_smul a m := by rw [f.map_smul, g.map_smul, Real.left_distrib]
  bounded := by
    rcases f.bounded with ⟨C1, hC1, h1⟩
    rcases g.bounded with ⟨C2, hC2, h2⟩
    refine ⟨C1 + C2, Real.add_nonneg' hC1 hC2, fun m => ?_⟩
    rw [Real.right_distrib]
    exact Real.le_trans (Real.abs_add _ _) (Real.add_le_add (h1 m) (h2 m))

def neg (f : DualALElem X φ) : DualALElem X φ where
  val m := -f.val m
  map_add m1 m2 := by rw [f.map_add, Real.neg_add]
  map_smul a m := by rw [f.map_smul, Real.mul_neg]
  bounded := by
    rcases f.bounded with ⟨C, hC, h⟩
    exact ⟨C, hC, fun m => by rw [Real.abs_neg]; exact h m⟩

noncomputable def smul (a : Real) (f : DualALElem X φ) : DualALElem X φ where
  val m := a * f.val m
  map_add m1 m2 := by rw [f.map_add, Real.left_distrib]
  map_smul b m := by rw [f.map_smul, ← Real.mul_assoc, Real.mul_comm a b, Real.mul_assoc]
  bounded := by
    rcases f.bounded with ⟨C, hC, h⟩
    refine ⟨Real.abs a * C, Real.mul_nonneg (Real.abs_nonneg a) hC, fun m => ?_⟩
    rw [Real.abs_mul, Real.mul_assoc]
    exact Real.mul_le_mul_of_nonneg_left (h m) (Real.abs_nonneg a)

def le (f g : DualALElem X φ) : Prop :=
  ∀ m : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero m → f.val m ≤ g.val m

-- Operator norm on M_φ^*: ‖f‖ = sup { |f(m)| | ‖m‖ ≤ 1 }
theorem dualNorm_bdd (f : DualALElem X φ) :
    ∃ B : Real, ∀ r : Real, (∃ m : AMSpaceElem X φ, m.amNorm ≤ 1 ∧ r = Real.abs (f.val m)) → r ≤ B := by
  rcases f.bounded with ⟨C, hC, h⟩
  refine ⟨C, fun r ⟨m, hm, hr⟩ => ?_⟩
  rw [hr]
  calc Real.abs (f.val m) ≤ C * m.amNorm := h m
    _ ≤ C * 1 := Real.mul_le_mul_of_nonneg_left hm hC
    _ = C := Real.mul_one C

noncomputable def dualNorm (f : DualALElem X φ) : Real :=
  Real.sSup (fun r : Real => ∃ m : AMSpaceElem X φ, m.amNorm ≤ 1 ∧ r = Real.abs (f.val m))
    ⟨0, AMSpaceElem.zero, by rw [amNorm_zero']; exact Real.zero_le_one',
      by rw [f.map_zero, Real.abs_zero']⟩
    (dualNorm_bdd f)

theorem dualNorm_nonneg (f : DualALElem X φ) : 0 ≤ f.dualNorm := by
  have hmem : (fun r : Real => ∃ m : AMSpaceElem X φ, m.amNorm ≤ 1 ∧ r = Real.abs (f.val m)) 0 :=
    ⟨AMSpaceElem.zero, by rw [amNorm_zero']; exact Real.zero_le_one',
      by rw [f.map_zero, Real.abs_zero']⟩
  exact Real.le_sSup hmem

theorem abs_val_le_dualNorm_of_norm_le_one (f : DualALElem X φ) {m : AMSpaceElem X φ}
    (hm : m.amNorm ≤ 1) : Real.abs (f.val m) ≤ f.dualNorm :=
  Real.le_sSup ⟨m, hm, rfl⟩

theorem abs_val_le_dualNorm (f : DualALElem X φ) (m : AMSpaceElem X φ) :
    Real.abs (f.val m) ≤ f.dualNorm * m.amNorm := by
  by_cases hm : m.amNorm = 0
  · have hm0 : m = AMSpaceElem.zero := (amSpaceBL X φ).norm_eq_zero hm
    rw [hm0, f.map_zero, Real.abs_zero', amNorm_zero', Real.mul_zero]
    exact Real.le_refl 0
  · have hmp : 0 < m.amNorm := ⟨AMSpaceElem.amNorm_nonneg m, Ne.symm hm⟩
    let u := AMSpaceElem.smul (Real.inv m.amNorm) m
    have hu : u.amNorm ≤ 1 := by
      have h1 : u.amNorm = Real.abs (Real.inv m.amNorm) * m.amNorm :=
        (amSpaceBL X φ).norm_smul (Real.inv m.amNorm) m
      rw [h1, Real.abs_of_nonneg (Real.inv_pos hmp).1, Real.mul_comm, Real.mul_inv_cancel hm]
      exact Real.le_refl 1
    have h2 := abs_val_le_dualNorm_of_norm_le_one f hu
    have h3 : f.val u = Real.inv m.amNorm * f.val m := f.map_smul _ _
    rw [h3, Real.abs_mul, Real.abs_of_nonneg (Real.inv_pos hmp).1] at h2
    have h4 := Real.mul_le_mul_of_nonneg_right h2 hmp.1
    rw [Real.mul_assoc, Real.mul_comm (Real.abs (f.val m)), ← Real.mul_assoc,
        Real.mul_comm (Real.inv m.amNorm), Real.mul_inv_cancel hm, Real.one_mul] at h4
    exact h4

theorem dualNorm_le_of_bound (f : DualALElem X φ) {C : Real} (_hC : 0 ≤ C)
    (h : ∀ m : AMSpaceElem X φ, m.amNorm ≤ 1 → Real.abs (f.val m) ≤ C) : f.dualNorm ≤ C :=
  Real.sSup_le fun _ ⟨m, hm, hr⟩ => hr ▸ h m hm

-- Riesz-Kantorovich positive part f^+ on M_φ^+
theorem posPartPos_bdd (f : DualALElem X φ) (m : AMSpaceElem X φ) :
    ∃ B : Real, ∀ r : Real,
      (∃ u : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero u ∧ AMSpaceElem.le u m ∧ r = f.val u) → r ≤ B := by
  refine ⟨f.dualNorm * m.amNorm, fun r ⟨u, hu0, hum, hr⟩ => ?_⟩
  rw [hr]
  have hu_norm : u.amNorm ≤ m.amNorm := by
    have habs : (amSpaceBL X φ).le ((amSpaceBL X φ).abs u) ((amSpaceBL X φ).abs m) := by
      rw [(amSpaceBL X φ).abs_of_nonneg hu0,
          (amSpaceBL X φ).abs_of_nonneg ((amSpaceBL X φ).le_trans hu0 hum)]
      exact hum
    exact (amSpaceBL X φ).norm_mono_abs habs
  calc f.val u ≤ Real.abs (f.val u) := Real.le_abs_self _
    _ ≤ f.dualNorm * u.amNorm := abs_val_le_dualNorm f u
    _ ≤ f.dualNorm * m.amNorm := Real.mul_le_mul_of_nonneg_left hu_norm (dualNorm_nonneg f)

noncomputable def posPartPos (f : DualALElem X φ) (m : AMSpaceElem X φ)
    (hm : AMSpaceElem.le AMSpaceElem.zero m) : Real :=
  Real.sSup (fun r : Real => ∃ u : AMSpaceElem X φ,
      AMSpaceElem.le AMSpaceElem.zero u ∧ AMSpaceElem.le u m ∧ r = f.val u)
    ⟨0, AMSpaceElem.zero, (amSpaceBL X φ).le_refl _, hm, f.map_zero.symm⟩
    (posPartPos_bdd f m)

theorem le_posPartPos (f : DualALElem X φ) {m u : AMSpaceElem X φ}
    (hm : AMSpaceElem.le AMSpaceElem.zero m) (hu0 : AMSpaceElem.le AMSpaceElem.zero u)
    (hum : AMSpaceElem.le u m) : f.val u ≤ posPartPos f m hm :=
  Real.le_sSup ⟨u, hu0, hum, rfl⟩

theorem posPartPos_le (f : DualALElem X φ) {m : AMSpaceElem X φ}
    (hm : AMSpaceElem.le AMSpaceElem.zero m) {B : Real}
    (hB : ∀ u, AMSpaceElem.le AMSpaceElem.zero u → AMSpaceElem.le u m → f.val u ≤ B) :
    posPartPos f m hm ≤ B :=
  Real.sSup_le fun _ ⟨u, hu0, hum, hr⟩ => hr ▸ hB u hu0 hum

theorem posPartPos_nonneg (f : DualALElem X φ) {m : AMSpaceElem X φ}
    (hm : AMSpaceElem.le AMSpaceElem.zero m) : 0 ≤ posPartPos f m hm := by
  have := le_posPartPos f hm ((amSpaceBL X φ).le_refl _) hm
  rwa [f.map_zero] at this

theorem posPartPos_add (f : DualALElem X φ) {m1 m2 : AMSpaceElem X φ}
    (h1 : AMSpaceElem.le AMSpaceElem.zero m1) (h2 : AMSpaceElem.le AMSpaceElem.zero m2) :
    posPartPos f (AMSpaceElem.add m1 m2)
      (by have := (amSpaceBL X φ).add_le_add h1 h2; rwa [(amSpaceBL X φ).zero_add] at this) =
    posPartPos f m1 h1 + posPartPos f m2 h2 := by
  have h12 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add m1 m2) := by
    have := (amSpaceBL X φ).add_le_add h1 h2; rwa [(amSpaceBL X φ).zero_add] at this
  apply Real.le_antisymm
  · apply posPartPos_le f h12; intro u hu0 hum
    rcases (amSpaceBL X φ).riesz_decomp hu0 h1 h2 hum with ⟨u1, u2, hu10, hu1m, hu20, hu2m, hu_eq⟩
    rw [← hu_eq, f.map_add]
    exact Real.add_le_add (le_posPartPos f h1 hu10 hu1m) (le_posPartPos f h2 hu20 hu2m)
  · apply Real.le_of_forall_pos_le_add; intro eps heps
    let half := eps * Real.inv 2
    have hhalf : 0 < half := Real.mul_pos heps (Real.inv_pos Real.zero_lt_two')
    have hex1 : ∃ u1, AMSpaceElem.le AMSpaceElem.zero u1 ∧ AMSpaceElem.le u1 m1 ∧
        posPartPos f m1 h1 - half ≤ f.val u1 :=
      Classical.byContradiction fun hnone => by
        have hle : posPartPos f m1 h1 ≤ posPartPos f m1 h1 - half :=
          posPartPos_le f h1 fun u1 hu10 hu1m =>
            ((Real.lt_or_ge (f.val u1) (posPartPos f m1 h1 - half)).resolve_right
              fun hge => hnone ⟨u1, hu10, hu1m, hge⟩).1
        have hlt : posPartPos f m1 h1 - half < posPartPos f m1 h1 := by
          have := Real.add_lt_add_left (Real.neg_lt_zero' hhalf) (posPartPos f m1 h1)
          rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hle hlt
    have hex2 : ∃ u2, AMSpaceElem.le AMSpaceElem.zero u2 ∧ AMSpaceElem.le u2 m2 ∧
        posPartPos f m2 h2 - half ≤ f.val u2 :=
      Classical.byContradiction fun hnone => by
        have hle : posPartPos f m2 h2 ≤ posPartPos f m2 h2 - half :=
          posPartPos_le f h2 fun u2 hu20 hu2m =>
            ((Real.lt_or_ge (f.val u2) (posPartPos f m2 h2 - half)).resolve_right
              fun hge => hnone ⟨u2, hu20, hu2m, hge⟩).1
        have hlt : posPartPos f m2 h2 - half < posPartPos f m2 h2 := by
          have := Real.add_lt_add_left (Real.neg_lt_zero' hhalf) (posPartPos f m2 h2)
          rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hle hlt
    rcases hex1 with ⟨u1, hu10, hu1m, hv1⟩
    rcases hex2 with ⟨u2, hu20, hu2m, hv2⟩
    have hu12_0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add u1 u2) := by
      have := (amSpaceBL X φ).add_le_add hu10 hu20; rwa [(amSpaceBL X φ).zero_add] at this
    have hu12_m : AMSpaceElem.le (AMSpaceElem.add u1 u2) (AMSpaceElem.add m1 m2) :=
      (amSpaceBL X φ).add_le_add hu1m hu2m
    have hle := le_posPartPos f h12 hu12_0 hu12_m
    rw [f.map_add] at hle
    have hsum : (posPartPos f m1 h1 - half) + (posPartPos f m2 h2 - half) ≤ posPartPos f (AMSpaceElem.add m1 m2) h12 :=
      Real.le_trans (Real.add_le_add hv1 hv2) hle
    have h2h : half + half = eps := by
      dsimp only [half]
      rw [← Real.left_distrib, ← Real.one_mul (Real.inv 2), ← Real.right_distrib,
          ← Real.two_eq_one_add_one', Real.mul_inv_cancel (Ne.symm Real.zero_lt_two'.2), Real.mul_one]
    have hadd := Real.add_le_add_right hsum eps
    have hlhs : (posPartPos f m1 h1 - half) + (posPartPos f m2 h2 - half) + eps =
        posPartPos f m1 h1 + posPartPos f m2 h2 := by
      calc (posPartPos f m1 h1 + -half) + (posPartPos f m2 h2 + -half) + eps
          = (posPartPos f m1 h1 + posPartPos f m2 h2) + (-(half + half) + eps) := by
            rw [Real.neg_add, Real.add_assoc (posPartPos f m1 h1),
                Real.add_comm (-half) (posPartPos f m2 h2 + -half),
                Real.add_assoc (posPartPos f m2 h2), ← Real.add_assoc (posPartPos f m1 h1),
                Real.add_assoc (posPartPos f m1 h1 + posPartPos f m2 h2)]
        _ = posPartPos f m1 h1 + posPartPos f m2 h2 := by
            rw [h2h, Real.add_left_neg, Real.add_zero]
    rwa [hlhs] at hadd

theorem posPartPos_smul (f : DualALElem X φ) {a : Real} (ha : 0 ≤ a) {m : AMSpaceElem X φ}
    (hm : AMSpaceElem.le AMSpaceElem.zero m) :
    posPartPos f (AMSpaceElem.smul a m) ((amSpaceBL X φ).smul_nonneg ha hm) =
    a * posPartPos f m hm := by
  by_cases ha0 : a = 0
  · subst ha0
    have hsm0 : AMSpaceElem.smul 0 m = AMSpaceElem.zero := (amSpaceBL X φ).toRealVecSpace.zero_smul m
    rw [Real.zero_mul]
    apply Real.le_antisymm
    · apply posPartPos_le; intro u hu0 hum
      rw [hsm0] at hum
      rw [(amSpaceBL X φ).le_antisymm hum hu0, f.map_zero]; exact Real.le_refl 0
    · exact posPartPos_nonneg f _
  · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
    have hinv : 0 < Real.inv a := Real.inv_pos hap
    apply Real.le_antisymm
    · apply posPartPos_le; intro u hu0 hum
      let v := AMSpaceElem.smul (Real.inv a) u
      have hv0 : AMSpaceElem.le AMSpaceElem.zero v := (amSpaceBL X φ).smul_nonneg hinv.1 hu0
      have hvm : AMSpaceElem.le v m := by
        have := (amSpaceBL X φ).smul_le_smul_of_nonneg hinv.1 hum
        change AMSpaceElem.le v ((amSpaceBL X φ).smul (Real.inv a) ((amSpaceBL X φ).smul a m)) at this
        rwa [← (amSpaceBL X φ).mul_smul, Real.mul_comm (Real.inv a), Real.mul_inv_cancel ha0,
             (amSpaceBL X φ).one_smul] at this
      have hle := Real.mul_le_mul_of_nonneg_left (le_posPartPos f hm hv0 hvm) ha
      have hfv : a * f.val v = f.val u := by
        dsimp only [v]; rw [f.map_smul, ← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul]
      rwa [hfv] at hle
    · have hle : posPartPos f m hm ≤ Real.inv a * posPartPos f (AMSpaceElem.smul a m) ((amSpaceBL X φ).smul_nonneg ha hm) := by
        apply posPartPos_le f hm; intro u hu0 hum
        have h1 := le_posPartPos f ((amSpaceBL X φ).smul_nonneg ha hm)
          ((amSpaceBL X φ).smul_nonneg ha hu0) ((amSpaceBL X φ).smul_le_smul_of_nonneg ha hum)
        rw [f.map_smul] at h1
        have h2 := Real.mul_le_mul_of_nonneg_left h1 hinv.1
        rwa [← Real.mul_assoc, Real.mul_comm (Real.inv a), Real.mul_inv_cancel ha0, Real.one_mul] at h2
      have h3 := Real.mul_le_mul_of_nonneg_left hle ha
      rwa [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul] at h3

-- Full linear positive part f^+ : M_φ^*
noncomputable def posPart (f : DualALElem X φ) : DualALElem X φ where
  val m := posPartPos f ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).le_sup_right m AMSpaceElem.zero) -
           posPartPos f ((amSpaceBL X φ).negPart m) ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero)
  map_add m1 m2 := by
    have hdiff : AMSpaceElem.add ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2))
        (AMSpaceElem.add ((amSpaceBL X φ).negPart m1) ((amSpaceBL X φ).negPart m2)) =
        AMSpaceElem.add ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2))
        (AMSpaceElem.add ((amSpaceBL X φ).posPart m1) ((amSpaceBL X φ).posPart m2)) := by
      apply AMSpaceElem.ext; intro x
      have h0 := congrArg (fun u : AMSpaceElem X φ => u.toFun x) ((amSpaceBL X φ).posPart_sub_negPart (AMSpaceElem.add m1 m2))
      have h1 := congrArg (fun u : AMSpaceElem X φ => u.toFun x) ((amSpaceBL X φ).posPart_sub_negPart m1)
      have h2 := congrArg (fun u : AMSpaceElem X φ => u.toFun x) ((amSpaceBL X φ).posPart_sub_negPart m2)
      change ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2)).toFun x +
        -((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2)).toFun x = m1.toFun x + m2.toFun x at h0
      change ((amSpaceBL X φ).posPart m1).toFun x + -((amSpaceBL X φ).negPart m1).toFun x = m1.toFun x at h1
      change ((amSpaceBL X φ).posPart m2).toFun x + -((amSpaceBL X φ).negPart m2).toFun x = m2.toFun x at h2
      change ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2)).toFun x +
        (((amSpaceBL X φ).negPart m1).toFun x + ((amSpaceBL X φ).negPart m2).toFun x) =
        ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2)).toFun x +
        (((amSpaceBL X φ).posPart m1).toFun x + ((amSpaceBL X φ).posPart m2).toFun x)
      let p0 := ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2)).toFun x
      let n0 := ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2)).toFun x
      let p1 := ((amSpaceBL X φ).posPart m1).toFun x
      let n1 := ((amSpaceBL X φ).negPart m1).toFun x
      let p2 := ((amSpaceBL X φ).posPart m2).toFun x
      let n2 := ((amSpaceBL X φ).negPart m2).toFun x
      have heq : p0 + -n0 = (p1 + -n1) + (p2 + -n2) := by rw [h0, h1, h2]
      have hadd := congrArg (· + (n0 + (n1 + n2))) heq
      have hl : (p0 + -n0) + (n0 + (n1 + n2)) = p0 + (n1 + n2) := by
        rw [Real.add_assoc p0, ← Real.add_assoc (-n0), Real.add_left_neg, Real.zero_add]
      have hr : ((p1 + -n1) + (p2 + -n2)) + (n0 + (n1 + n2)) = n0 + (p1 + p2) := by
        calc ((p1 + -n1) + (p2 + -n2)) + (n0 + (n1 + n2))
            = n0 + (((p1 + -n1) + n1) + ((p2 + -n2) + n2)) := by
              rw [Real.add_comm _ (n0 + (n1 + n2)), Real.add_assoc n0]
              congr 1
              rw [Real.add_comm (n1 + n2), Real.add_assoc (p1 + -n1),
                  Real.add_comm (p2 + -n2) (n1 + n2), Real.add_assoc n1 n2 (p2 + -n2),
                  ← Real.add_assoc (p1 + -n1) n1, Real.add_comm n2 (p2 + -n2)]
          _ = n0 + (p1 + p2) := by
              rw [Real.add_assoc p1, Real.add_left_neg, Real.add_zero,
                  Real.add_assoc p2, Real.add_left_neg, Real.add_zero]
      rw [hl, hr] at hadd; exact hadd
    have hp0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2)) :=
      (amSpaceBL X φ).le_sup_right (AMSpaceElem.add m1 m2) AMSpaceElem.zero
    have hn0 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2)) :=
      (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg (AMSpaceElem.add m1 m2)) AMSpaceElem.zero
    have hp1 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m1) :=
      (amSpaceBL X φ).le_sup_right m1 AMSpaceElem.zero
    have hn1 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m1) :=
      (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m1) AMSpaceElem.zero
    have hp2 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m2) :=
      (amSpaceBL X φ).le_sup_right m2 AMSpaceElem.zero
    have hn2 : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m2) :=
      (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m2) AMSpaceElem.zero
    have hn12 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add ((amSpaceBL X φ).negPart m1) ((amSpaceBL X φ).negPart m2)) := by
      have := (amSpaceBL X φ).add_le_add hn1 hn2; rwa [(amSpaceBL X φ).zero_add] at this
    have hp12 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add ((amSpaceBL X φ).posPart m1) ((amSpaceBL X φ).posPart m2)) := by
      have := (amSpaceBL X φ).add_le_add hp1 hp2; rwa [(amSpaceBL X φ).zero_add] at this
    have hL : AMSpaceElem.le AMSpaceElem.zero
        (AMSpaceElem.add ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2))
          (AMSpaceElem.add ((amSpaceBL X φ).negPart m1) ((amSpaceBL X φ).negPart m2))) := by
      have := (amSpaceBL X φ).add_le_add hp0 hn12; rwa [(amSpaceBL X φ).zero_add] at this
    have hR : AMSpaceElem.le AMSpaceElem.zero
        (AMSpaceElem.add ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2))
          (AMSpaceElem.add ((amSpaceBL X φ).posPart m1) ((amSpaceBL X φ).posPart m2))) := by
      have := (amSpaceBL X φ).add_le_add hn0 hp12; rwa [(amSpaceBL X φ).zero_add] at this
    have heq : posPartPos f _ hL = posPartPos f _ hR := by
      congr 1
    rw [posPartPos_add f hp0 hn12, posPartPos_add f hn1 hn2,
        posPartPos_add f hn0 hp12, posPartPos_add f hp1 hp2] at heq
    let a0 := posPartPos f ((amSpaceBL X φ).posPart (AMSpaceElem.add m1 m2)) hp0
    let b0 := posPartPos f ((amSpaceBL X φ).negPart (AMSpaceElem.add m1 m2)) hn0
    let a1 := posPartPos f ((amSpaceBL X φ).posPart m1) hp1
    let b1 := posPartPos f ((amSpaceBL X φ).negPart m1) hn1
    let a2 := posPartPos f ((amSpaceBL X φ).posPart m2) hp2
    let b2 := posPartPos f ((amSpaceBL X φ).negPart m2) hn2
    change a0 + -b0 = (a1 + -b1) + (a2 + -b2)
    have hstep := congrArg (· + (-b0 + (-b1 + -b2))) heq
    have hl : (a0 + (b1 + b2)) + (-b0 + (-b1 + -b2)) = a0 + -b0 := by
      calc (a0 + (b1 + b2)) + (-b0 + (-b1 + -b2))
          = (a0 + -b0) + ((b1 + -b1) + (b2 + -b2)) := by
            rw [Real.add_assoc a0, Real.add_comm (b1 + b2) (-b0 + (-b1 + -b2)),
                Real.add_assoc (-b0), ← Real.add_assoc a0 (-b0)]
            congr 1
            rw [Real.add_comm (-b1 + -b2), Real.add_assoc b1, Real.add_comm b2 (-b1 + -b2),
                Real.add_assoc (-b1), ← Real.add_assoc b1 (-b1), Real.add_comm (-b2) b2]
        _ = a0 + -b0 := by rw [Real.add_right_neg, Real.add_right_neg, Real.add_zero, Real.add_zero]
    have hr : (b0 + (a1 + a2)) + (-b0 + (-b1 + -b2)) = (a1 + -b1) + (a2 + -b2) := by
      calc (b0 + (a1 + a2)) + (-b0 + (-b1 + -b2))
          = (b0 + -b0) + ((a1 + -b1) + (a2 + -b2)) := by
            rw [Real.add_assoc b0, Real.add_comm (a1 + a2) (-b0 + (-b1 + -b2)),
                Real.add_assoc (-b0), ← Real.add_assoc b0 (-b0)]
            congr 1
            rw [Real.add_comm (-b1 + -b2), Real.add_assoc a1, Real.add_comm a2 (-b1 + -b2),
                Real.add_assoc (-b1), ← Real.add_assoc a1 (-b1), Real.add_comm (-b2) a2]
        _ = (a1 + -b1) + (a2 + -b2) := by rw [Real.add_right_neg, Real.zero_add]
    rw [hl, hr] at hstep; exact hstep
  map_smul a m := by
    have hp : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m) :=
      (amSpaceBL X φ).le_sup_right m AMSpaceElem.zero
    have hn : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m) :=
      (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero
    rcases Real.lt_or_ge a 0 with haneg | ha0
    · have hna : 0 ≤ -a := (Real.neg_pos' haneg).1
      have hpm : (amSpaceBL X φ).posPart (AMSpaceElem.smul a m) =
          AMSpaceElem.smul (-a) ((amSpaceBL X φ).negPart m) := by
        apply (amSpaceBL X φ).le_antisymm
        · apply (amSpaceBL X φ).sup_le
          · have h1 : AMSpaceElem.smul a m = AMSpaceElem.smul (-a) (AMSpaceElem.neg m) := by
              apply AMSpaceElem.ext; intro x
              change a * m.toFun x = (-a) * (-m.toFun x)
              rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
            rw [h1]
            exact (amSpaceBL X φ).smul_le_smul_of_nonneg hna ((amSpaceBL X φ).le_sup_left _ _)
          · exact (amSpaceBL X φ).smul_nonneg hna hn
        · have h1 : AMSpaceElem.le (AMSpaceElem.neg m)
              (AMSpaceElem.smul (Real.inv (-a)) ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m))) := by
            have hle := (amSpaceBL X φ).smul_le_smul_of_nonneg (Real.inv_pos (Real.neg_pos' haneg)).1
              ((amSpaceBL X φ).le_sup_left (AMSpaceElem.smul a m) AMSpaceElem.zero)
            have heq : AMSpaceElem.smul (Real.inv (-a)) (AMSpaceElem.smul a m) = AMSpaceElem.neg m := by
              apply AMSpaceElem.ext; intro x
              change Real.inv (-a) * (a * m.toFun x) = -m.toFun x
              have hinv : Real.inv (-a) * a = -1 := by
                have := Real.mul_inv_cancel (Ne.symm (Real.neg_pos' haneg).2)
                rw [Real.neg_mul] at this
                have h2 := congrArg (-·) this
                rw [Real.neg_neg, Real.mul_comm] at h2; exact h2
              rw [← Real.mul_assoc, hinv, Real.neg_mul, Real.one_mul]
            exact heq ▸ hle
          have h2 : AMSpaceElem.le ((amSpaceBL X φ).negPart m)
              (AMSpaceElem.smul (Real.inv (-a)) ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m))) :=
            (amSpaceBL X φ).sup_le h1 ((amSpaceBL X φ).smul_nonneg (Real.inv_pos (Real.neg_pos' haneg)).1
              ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero))
          have h3 := (amSpaceBL X φ).smul_le_smul_of_nonneg hna h2
          change AMSpaceElem.le _ ((amSpaceBL X φ).smul (-a) ((amSpaceBL X φ).smul (Real.inv (-a)) _)) at h3
          rwa [← (amSpaceBL X φ).mul_smul, Real.mul_inv_cancel (Ne.symm (Real.neg_pos' haneg).2),
               (amSpaceBL X φ).one_smul] at h3
      have hnm : (amSpaceBL X φ).negPart (AMSpaceElem.smul a m) =
          AMSpaceElem.smul (-a) ((amSpaceBL X φ).posPart m) := by
        apply (amSpaceBL X φ).le_antisymm
        · apply (amSpaceBL X φ).sup_le
          · have h1 : AMSpaceElem.neg (AMSpaceElem.smul a m) = AMSpaceElem.smul (-a) m := by
              apply AMSpaceElem.ext; intro x
              change -(a * m.toFun x) = (-a) * m.toFun x
              rw [Real.neg_mul]
            change AMSpaceElem.le (AMSpaceElem.neg (AMSpaceElem.smul a m)) _
            rw [h1]
            exact (amSpaceBL X φ).smul_le_smul_of_nonneg hna ((amSpaceBL X φ).le_sup_left _ _)
          · exact (amSpaceBL X φ).smul_nonneg hna hp
        · have h1 : AMSpaceElem.le m
              (AMSpaceElem.smul (Real.inv (-a)) ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m))) := by
            have hle := (amSpaceBL X φ).smul_le_smul_of_nonneg (Real.inv_pos (Real.neg_pos' haneg)).1
              ((amSpaceBL X φ).le_sup_left (AMSpaceElem.neg (AMSpaceElem.smul a m)) AMSpaceElem.zero)
            have heq : AMSpaceElem.smul (Real.inv (-a)) (AMSpaceElem.neg (AMSpaceElem.smul a m)) = m := by
              apply AMSpaceElem.ext; intro x
              change Real.inv (-a) * (-(a * m.toFun x)) = m.toFun x
              rw [← Real.neg_mul, ← Real.mul_assoc, Real.mul_comm (Real.inv (-a)),
                  Real.mul_inv_cancel (Ne.symm (Real.neg_pos' haneg).2), Real.one_mul]
            change AMSpaceElem.le (AMSpaceElem.smul (Real.inv (-a)) (AMSpaceElem.neg (AMSpaceElem.smul a m)))
              (AMSpaceElem.smul (Real.inv (-a)) ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m))) at hle
            rw [heq] at hle; exact hle
          have h2 : AMSpaceElem.le ((amSpaceBL X φ).posPart m)
              (AMSpaceElem.smul (Real.inv (-a)) ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m))) :=
            (amSpaceBL X φ).sup_le h1 ((amSpaceBL X φ).smul_nonneg (Real.inv_pos (Real.neg_pos' haneg)).1
              ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero))
          have h3 := (amSpaceBL X φ).smul_le_smul_of_nonneg hna h2
          change AMSpaceElem.le _ ((amSpaceBL X φ).smul (-a) ((amSpaceBL X φ).smul (Real.inv (-a)) _)) at h3
          rwa [← (amSpaceBL X φ).mul_smul, Real.mul_inv_cancel (Ne.symm (Real.neg_pos' haneg).2),
               (amSpaceBL X φ).one_smul] at h3
      have hpp : posPartPos f ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
          (-a) * posPartPos f ((amSpaceBL X φ).negPart m) hn := by
        have h := posPartPos_smul f hna hn
        have heq : posPartPos f ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
            posPartPos f (AMSpaceElem.smul (-a) ((amSpaceBL X φ).negPart m)) ((amSpaceBL X φ).smul_nonneg hna hn) := by
          congr 1
        rw [heq]; exact h
      have hpn : posPartPos f ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
          (-a) * posPartPos f ((amSpaceBL X φ).posPart m) hp := by
        have h := posPartPos_smul f hna hp
        have heq : posPartPos f ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
            posPartPos f (AMSpaceElem.smul (-a) ((amSpaceBL X φ).posPart m)) ((amSpaceBL X φ).smul_nonneg hna hp) := by
          congr 1
        rw [heq]; exact h
      rw [hpp, hpn]
      change (-a) * posPartPos f ((amSpaceBL X φ).negPart m) hn + -((-a) * posPartPos f ((amSpaceBL X φ).posPart m) hp) =
        a * (posPartPos f ((amSpaceBL X φ).posPart m) hp + -posPartPos f ((amSpaceBL X φ).negPart m) hn)
      rw [Real.neg_mul, Real.neg_mul, Real.neg_neg, Real.add_comm, Real.left_distrib, Real.mul_neg]
    · have hpm : (amSpaceBL X φ).posPart (AMSpaceElem.smul a m) =
          AMSpaceElem.smul a ((amSpaceBL X φ).posPart m) := by
        by_cases ha : a = 0
        · subst ha
          have h0 : AMSpaceElem.smul 0 m = AMSpaceElem.zero := (amSpaceBL X φ).toRealVecSpace.zero_smul m
          have h0' : AMSpaceElem.smul 0 ((amSpaceBL X φ).posPart m) = AMSpaceElem.zero :=
            (amSpaceBL X φ).toRealVecSpace.zero_smul _
          rw [h0, h0']
          exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_refl _))
            ((amSpaceBL X φ).le_sup_right _ _)
        · have hap : 0 < a := ⟨ha0, Ne.symm ha⟩
          apply (amSpaceBL X φ).le_antisymm
          · exact (amSpaceBL X φ).sup_le ((amSpaceBL X φ).smul_le_smul_of_nonneg ha0 ((amSpaceBL X φ).le_sup_left _ _))
              ((amSpaceBL X φ).smul_nonneg ha0 hp)
          · have h1 := (amSpaceBL X φ).smul_le_smul_of_nonneg (Real.inv_pos hap).1
              ((amSpaceBL X φ).le_sup_left (AMSpaceElem.smul a m) AMSpaceElem.zero)
            change AMSpaceElem.le ((amSpaceBL X φ).smul (Real.inv a) ((amSpaceBL X φ).smul a m)) _ at h1
            rw [← (amSpaceBL X φ).mul_smul, Real.mul_comm (Real.inv a), Real.mul_inv_cancel ha, (amSpaceBL X φ).one_smul] at h1
            have h2 := (amSpaceBL X φ).sup_le h1 ((amSpaceBL X φ).smul_nonneg (Real.inv_pos hap).1
              ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero))
            have h3 := (amSpaceBL X φ).smul_le_smul_of_nonneg ha0 h2
            change AMSpaceElem.le _ ((amSpaceBL X φ).smul a ((amSpaceBL X φ).smul (Real.inv a) _)) at h3
            rwa [← (amSpaceBL X φ).mul_smul, Real.mul_inv_cancel ha, (amSpaceBL X φ).one_smul] at h3
      have hnm : (amSpaceBL X φ).negPart (AMSpaceElem.smul a m) =
          AMSpaceElem.smul a ((amSpaceBL X φ).negPart m) := by
        by_cases ha : a = 0
        · subst ha
          have h0 : AMSpaceElem.smul 0 m = AMSpaceElem.zero := (amSpaceBL X φ).toRealVecSpace.zero_smul m
          have h0' : AMSpaceElem.smul 0 ((amSpaceBL X φ).negPart m) = AMSpaceElem.zero :=
            (amSpaceBL X φ).toRealVecSpace.zero_smul _
          rw [h0, h0']
          change (amSpaceBL X φ).sup ((amSpaceBL X φ).neg (amSpaceBL X φ).zero) (amSpaceBL X φ).zero = (amSpaceBL X φ).zero
          rw [(amSpaceBL X φ).neg_zero]
          exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_refl _))
            ((amSpaceBL X φ).le_sup_right _ _)
        · have hap : 0 < a := ⟨ha0, Ne.symm ha⟩
          apply (amSpaceBL X φ).le_antisymm
          · apply (amSpaceBL X φ).sup_le
            · have hneg : AMSpaceElem.neg (AMSpaceElem.smul a m) = AMSpaceElem.smul a (AMSpaceElem.neg m) := by
                apply AMSpaceElem.ext; intro x
                change -(a * m.toFun x) = a * (-m.toFun x); rw [Real.mul_neg]
              change AMSpaceElem.le (AMSpaceElem.neg (AMSpaceElem.smul a m)) _
              rw [hneg]
              exact (amSpaceBL X φ).smul_le_smul_of_nonneg ha0 ((amSpaceBL X φ).le_sup_left _ _)
            · exact (amSpaceBL X φ).smul_nonneg ha0 hn
          · have h1 := (amSpaceBL X φ).smul_le_smul_of_nonneg (Real.inv_pos hap).1
              ((amSpaceBL X φ).le_sup_left (AMSpaceElem.neg (AMSpaceElem.smul a m)) AMSpaceElem.zero)
            have hneg : AMSpaceElem.smul (Real.inv a) (AMSpaceElem.neg (AMSpaceElem.smul a m)) = AMSpaceElem.neg m := by
              apply AMSpaceElem.ext; intro x
              change Real.inv a * (-(a * m.toFun x)) = -m.toFun x
              rw [Real.mul_neg, ← Real.mul_assoc, Real.mul_comm (Real.inv a), Real.mul_inv_cancel ha, Real.one_mul]
            have h1' : AMSpaceElem.le (AMSpaceElem.neg m)
                (AMSpaceElem.smul (Real.inv a) ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m))) := hneg ▸ h1
            have h2 := (amSpaceBL X φ).sup_le h1' ((amSpaceBL X φ).smul_nonneg (Real.inv_pos hap).1
              ((amSpaceBL X φ).le_sup_right _ AMSpaceElem.zero))
            have h3 := (amSpaceBL X φ).smul_le_smul_of_nonneg ha0 h2
            change AMSpaceElem.le _ ((amSpaceBL X φ).smul a ((amSpaceBL X φ).smul (Real.inv a) _)) at h3
            rwa [← (amSpaceBL X φ).mul_smul, Real.mul_inv_cancel ha, (amSpaceBL X φ).one_smul] at h3
      have hpp : posPartPos f ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
          a * posPartPos f ((amSpaceBL X φ).posPart m) hp := by
        have h := posPartPos_smul f ha0 hp
        have heq : posPartPos f ((amSpaceBL X φ).posPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
            posPartPos f (AMSpaceElem.smul a ((amSpaceBL X φ).posPart m)) ((amSpaceBL X φ).smul_nonneg ha0 hp) := by
          congr 1
        rw [heq]; exact h
      have hpn : posPartPos f ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
          a * posPartPos f ((amSpaceBL X φ).negPart m) hn := by
        have h := posPartPos_smul f ha0 hn
        have heq : posPartPos f ((amSpaceBL X φ).negPart (AMSpaceElem.smul a m)) ((amSpaceBL X φ).le_sup_right _ _) =
            posPartPos f (AMSpaceElem.smul a ((amSpaceBL X φ).negPart m)) ((amSpaceBL X φ).smul_nonneg ha0 hn) := by
          congr 1
        rw [heq]; exact h
      rw [hpp, hpn]
      change a * posPartPos f ((amSpaceBL X φ).posPart m) hp + -(a * posPartPos f ((amSpaceBL X φ).negPart m) hn) =
        a * (posPartPos f ((amSpaceBL X φ).posPart m) hp + -posPartPos f ((amSpaceBL X φ).negPart m) hn)
      rw [Real.left_distrib, Real.mul_neg]
  bounded := by
    refine ⟨f.dualNorm, dualNorm_nonneg f, fun m => ?_⟩
    have hp := (amSpaceBL X φ).le_sup_right m AMSpaceElem.zero
    have hn := (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero
    have hp_le : posPartPos f ((amSpaceBL X φ).posPart m) hp ≤ f.dualNorm * m.amNorm := by
      apply posPartPos_le; intro u hu0 hum
      have hu_norm : u.amNorm ≤ m.amNorm := by
        have habs : (amSpaceBL X φ).le ((amSpaceBL X φ).abs u) ((amSpaceBL X φ).abs m) := by
          rw [(amSpaceBL X φ).abs_of_nonneg hu0]
          exact (amSpaceBL X φ).le_trans hum
            ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_left _ _) ((amSpaceBL X φ).abs_nonneg m))
        exact (amSpaceBL X φ).norm_mono_abs habs
      exact Real.le_trans (Real.le_abs_self _)
        (Real.le_trans (abs_val_le_dualNorm f u) (Real.mul_le_mul_of_nonneg_left hu_norm (dualNorm_nonneg f)))
    have hn_le : posPartPos f ((amSpaceBL X φ).negPart m) hn ≤ f.dualNorm * m.amNorm := by
      apply posPartPos_le; intro u hu0 hum
      have hu_norm : u.amNorm ≤ m.amNorm := by
        have habs : (amSpaceBL X φ).le ((amSpaceBL X φ).abs u) ((amSpaceBL X φ).abs m) := by
          rw [(amSpaceBL X φ).abs_of_nonneg hu0]
          exact (amSpaceBL X φ).le_trans hum
            ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_sup_right _ _) ((amSpaceBL X φ).abs_nonneg m))
        exact (amSpaceBL X φ).norm_mono_abs habs
      exact Real.le_trans (Real.le_abs_self _)
        (Real.le_trans (abs_val_le_dualNorm f u) (Real.mul_le_mul_of_nonneg_left hu_norm (dualNorm_nonneg f)))
    have hp0 := posPartPos_nonneg f hp
    have hn0 := posPartPos_nonneg f hn
    rw [Real.abs_le]
    constructor
    · have h1 := Real.neg_le_neg hn_le
      have h2 := Real.add_le_add hp0 h1
      rwa [Real.zero_add] at h2
    · have h1 : -posPartPos f ((amSpaceBL X φ).negPart m) hn ≤ 0 := by
        have := Real.neg_le_neg hn0; rwa [Real.neg_zero] at this
      have h2 := Real.add_le_add hp_le h1
      rwa [Real.add_zero] at h2

theorem posPart_val_of_nonneg (f : DualALElem X φ) {m : AMSpaceElem X φ}
    (hm : AMSpaceElem.le AMSpaceElem.zero m) :
    (posPart f).val m = posPartPos f m hm := by
  dsimp only [posPart]
  have hp : (amSpaceBL X φ).posPart m = m :=
    (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le ((amSpaceBL X φ).le_refl _) hm)
      ((amSpaceBL X φ).le_sup_left _ _)
  have hn : (amSpaceBL X φ).negPart m = AMSpaceElem.zero := by
    have hnm : AMSpaceElem.le (AMSpaceElem.neg m) AMSpaceElem.zero := by
      have := (amSpaceBL X φ).neg_le_neg hm; rwa [(amSpaceBL X φ).neg_zero] at this
    exact (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).sup_le hnm ((amSpaceBL X φ).le_refl _))
      ((amSpaceBL X φ).le_sup_right _ _)
  have h1 : posPartPos f ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).le_sup_right m AMSpaceElem.zero) =
      posPartPos f m hm := by congr 1
  have h2 : posPartPos f ((amSpaceBL X φ).negPart m) ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero) = 0 := by
    apply Real.le_antisymm
    · apply posPartPos_le; intro u hu0 hum
      rw [hn] at hum
      rw [(amSpaceBL X φ).le_antisymm hum hu0, f.map_zero]; exact Real.le_refl 0
    · exact posPartPos_nonneg f _
  rw [h1, h2]
  change posPartPos f m hm + -0 = posPartPos f m hm
  rw [Real.neg_zero, Real.add_zero]

noncomputable def sup (f g : DualALElem X φ) : DualALElem X φ :=
  add f (posPart (add g (neg f)))

theorem le_sup_left (f g : DualALElem X φ) : le f (sup f g) := by
  intro m hm
  change f.val m ≤ f.val m + (posPart (add g (neg f))).val m
  rw [posPart_val_of_nonneg _ hm]
  have := Real.add_le_add_left (posPartPos_nonneg (add g (neg f)) hm) (f.val m)
  rwa [Real.add_zero] at this

theorem le_sup_right (f g : DualALElem X φ) : le g (sup f g) := by
  intro m hm
  change g.val m ≤ f.val m + (posPart (add g (neg f))).val m
  rw [posPart_val_of_nonneg _ hm]
  have h := le_posPartPos (add g (neg f)) hm hm ((amSpaceBL X φ).le_refl m)
  change g.val m + -f.val m ≤ posPartPos (add g (neg f)) m hm at h
  have h2 := Real.add_le_add_left h (f.val m)
  have hl : f.val m + (g.val m + -f.val m) = g.val m := by
    rw [Real.add_comm (g.val m), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
  rwa [hl] at h2

theorem sup_le {f g h : DualALElem X φ} (hf : le f h) (hg : le g h) : le (sup f g) h := by
  intro m hm
  change f.val m + (posPart (add g (neg f))).val m ≤ h.val m
  rw [posPart_val_of_nonneg _ hm]
  have hle : posPartPos (add g (neg f)) m hm ≤ h.val m + -f.val m := by
    apply posPartPos_le; intro u hu0 hum
    change g.val u + -f.val u ≤ h.val m + -f.val m
    have hmu : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add m (AMSpaceElem.neg u)) := by
      have := (amSpaceBL X φ).add_le_add_right hum (AMSpaceElem.neg u)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hgu := hg u hu0
    have hfmu := hf (AMSpaceElem.add m (AMSpaceElem.neg u)) hmu
    rw [f.map_add, f.map_neg, h.map_add, h.map_neg] at hfmu
    have hsum := Real.add_le_add hgu hfmu
    have hl : g.val u + (f.val m + -f.val u) = (g.val u + -f.val u) + f.val m := by
      rw [Real.add_comm (f.val m), ← Real.add_assoc, Real.add_comm (g.val u + -f.val u)]
    have hr : h.val u + (h.val m + -h.val u) = h.val m := by
      rw [Real.add_comm (h.val m), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
    rw [hl, hr] at hsum
    have h3 := Real.add_le_add_right hsum (-f.val m)
    rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h3
  have h2 := Real.add_le_add_left hle (f.val m)
  have hr : f.val m + (h.val m + -f.val m) = h.val m := by
    rw [Real.add_comm (h.val m), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
  rwa [hr] at h2

-- Key AL-space identity: ‖f‖ = |f|(e) = (sup f (-f))(e)
theorem dualNorm_eq_abs_unit (f : DualALElem X φ) :
    f.dualNorm = (sup f (neg f)).val AMSpaceElem.unit := by
  have he0 : AMSpaceElem.le (X := X) (φ := φ) AMSpaceElem.zero AMSpaceElem.unit := by
    intro x hx; exact φ.map_nonneg hx
  have habs_nonneg : le zero (sup f (neg f)) := by
    intro m hm
    have h1 := le_sup_left f (neg f) m hm
    have h2 := le_sup_right f (neg f) m hm
    change -f.val m ≤ (sup f (neg f)).val m at h2
    have hsum := Real.add_le_add h1 h2
    rw [Real.add_right_neg] at hsum
    change 0 ≤ (sup f (neg f)).val m
    rcases Real.lt_or_ge ((sup f (neg f)).val m) 0 with hlt | hge
    · exfalso
      have h1 : (sup f (neg f)).val m + (sup f (neg f)).val m < 0 + 0 := by
        have ha := Real.add_lt_add_right hlt ((sup f (neg f)).val m)
        have hb := Real.add_lt_add_left hlt 0
        exact Real.lt_trans ha hb
      rw [Real.add_zero] at h1
      exact Real.not_lt_of_ge hsum h1
    · exact hge
  apply Real.le_antisymm
  · apply dualNorm_le_of_bound f (habs_nonneg AMSpaceElem.unit he0)
    intro m hm
    have hme : AMSpaceElem.le ((amSpaceBL X φ).abs m) AMSpaceElem.unit := by
      have h := le_amNorm_smul_unit' ((amSpaceBL X φ).abs m)
      have hnorm : ((amSpaceBL X φ).abs m).amNorm = m.amNorm := (amSpaceBL X φ).norm_abs m
      rw [hnorm] at h
      exact (amSpaceBL X φ).le_trans h (fun x hx => by
        change m.amNorm * φ.toFun x ≤ φ.toFun x
        have := Real.mul_le_mul_of_nonneg_right hm (φ.map_nonneg hx)
        rwa [Real.one_mul] at this)
    have hpm : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).posPart m) := (amSpaceBL X φ).le_sup_right _ _
    have hnm : AMSpaceElem.le AMSpaceElem.zero ((amSpaceBL X φ).negPart m) := (amSpaceBL X φ).le_sup_right _ _
    have h1 : f.val m ≤ (sup f (neg f)).val AMSpaceElem.unit := by
      have hm_eq := (amSpaceBL X φ).posPart_sub_negPart m
      have hval : f.val m = f.val ((amSpaceBL X φ).posPart m) + (-f.val ((amSpaceBL X φ).negPart m)) := by
        have := congrArg f.val hm_eq
        rw [f.map_add, f.map_neg] at this; exact this.symm
      rw [hval]
      calc f.val ((amSpaceBL X φ).posPart m) + (-f.val ((amSpaceBL X φ).negPart m))
          ≤ (sup f (neg f)).val ((amSpaceBL X φ).posPart m) +
            (sup f (neg f)).val ((amSpaceBL X φ).negPart m) :=
            Real.add_le_add (le_sup_left f (neg f) _ hpm) (le_sup_right f (neg f) _ hnm)
        _ = (sup f (neg f)).val ((amSpaceBL X φ).abs m) := by
            rw [← (sup f (neg f)).map_add]
            exact congrArg (sup f (neg f)).val ((amSpaceBL X φ).posPart_add_negPart m)
        _ ≤ (sup f (neg f)).val AMSpaceElem.unit := by
            have hdiff : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg ((amSpaceBL X φ).abs m))) := by
              have := (amSpaceBL X φ).add_le_add_right hme (AMSpaceElem.neg ((amSpaceBL X φ).abs m))
              rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
            have h0 := habs_nonneg _ hdiff
            change 0 ≤ (sup f (neg f)).val (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg ((amSpaceBL X φ).abs m))) at h0
            rw [(sup f (neg f)).map_add, (sup f (neg f)).map_neg] at h0
            have := Real.add_le_add_right h0 ((sup f (neg f)).val ((amSpaceBL X φ).abs m))
            rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
    have h2 : -f.val m ≤ (sup f (neg f)).val AMSpaceElem.unit := by
      have hm_eq := (amSpaceBL X φ).posPart_sub_negPart m
      have hval : -f.val m = (-f.val ((amSpaceBL X φ).posPart m)) + f.val ((amSpaceBL X φ).negPart m) := by
        have := congrArg (fun u => -f.val u) hm_eq
        rw [f.map_add, f.map_neg, Real.neg_add, Real.neg_neg] at this; exact this.symm
      rw [hval]
      calc (-f.val ((amSpaceBL X φ).posPart m)) + f.val ((amSpaceBL X φ).negPart m)
          ≤ (sup f (neg f)).val ((amSpaceBL X φ).posPart m) +
            (sup f (neg f)).val ((amSpaceBL X φ).negPart m) :=
            Real.add_le_add (le_sup_right f (neg f) _ hpm) (le_sup_left f (neg f) _ hnm)
        _ = (sup f (neg f)).val ((amSpaceBL X φ).abs m) := by
            rw [← (sup f (neg f)).map_add]
            exact congrArg (sup f (neg f)).val ((amSpaceBL X φ).posPart_add_negPart m)
        _ ≤ (sup f (neg f)).val AMSpaceElem.unit := by
            have hdiff : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg ((amSpaceBL X φ).abs m))) := by
              have := (amSpaceBL X φ).add_le_add_right hme (AMSpaceElem.neg ((amSpaceBL X φ).abs m))
              rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
            have h0 := habs_nonneg _ hdiff
            change 0 ≤ (sup f (neg f)).val (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg ((amSpaceBL X φ).abs m))) at h0
            rw [(sup f (neg f)).map_add, (sup f (neg f)).map_neg] at h0
            have := Real.add_le_add_right h0 ((sup f (neg f)).val ((amSpaceBL X φ).abs m))
            rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
    rw [Real.abs_le]
    exact ⟨by have := Real.neg_le_neg h2; rwa [Real.neg_neg] at this, h1⟩
  · -- (sup f (-f))(e) = f(e) + ((-f) - f)^+(e) = sup_{0 ≤ u ≤ e} f(e - 2u) ≤ ‖f‖
    change f.val AMSpaceElem.unit + (posPart (add (neg f) (neg f))).val AMSpaceElem.unit ≤ f.dualNorm
    rw [posPart_val_of_nonneg _ he0]
    have hle : posPartPos (add (neg f) (neg f)) AMSpaceElem.unit he0 ≤ f.dualNorm + -f.val AMSpaceElem.unit := by
      apply posPartPos_le; intro u hu0 hue
      change (-f.val u) + (-f.val u) ≤ f.dualNorm + -f.val AMSpaceElem.unit
      let w := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add u u))
      have hw_norm : w.amNorm ≤ 1 := by
        apply AMSpaceElem.amNorm_le _ Real.zero_le_one'
        intro x hx
        have hu_x : 0 ≤ u.toFun x := hu0 x hx
        have hue_x : u.toFun x ≤ φ.toFun x := hue x hx
        change Real.abs (φ.toFun x + -(u.toFun x + u.toFun x)) ≤ 1 * φ.toFun x
        rw [Real.one_mul, Real.abs_le]
        constructor
        · have h2u : u.toFun x + u.toFun x ≤ φ.toFun x + φ.toFun x := Real.add_le_add hue_x hue_x
          have hneg := Real.neg_le_neg h2u
          have hadd := Real.add_le_add_left hneg (φ.toFun x)
          have hl : φ.toFun x + -(φ.toFun x + φ.toFun x) = -φ.toFun x := by
            rw [Real.neg_add, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
          rwa [hl] at hadd
        · have h2u : 0 ≤ u.toFun x + u.toFun x := Real.add_nonneg' hu_x hu_x
          have hneg : -(u.toFun x + u.toFun x) ≤ 0 := by have := Real.neg_le_neg h2u; rwa [Real.neg_zero] at this
          have := Real.add_le_add_left hneg (φ.toFun x); rwa [Real.add_zero] at this
      have hfw := abs_val_le_dualNorm_of_norm_le_one f hw_norm
      have hfw' : f.val w ≤ f.dualNorm := Real.le_trans (Real.le_abs_self _) hfw
      dsimp only [w] at hfw'
      rw [f.map_add, f.map_neg, f.map_add, Real.neg_add] at hfw'
      have h3 := Real.add_le_add_right hfw' (-f.val AMSpaceElem.unit)
      have hl : (f.val AMSpaceElem.unit + (-f.val u + -f.val u)) + -f.val AMSpaceElem.unit =
          -f.val u + -f.val u := by
        rw [Real.add_comm (f.val AMSpaceElem.unit), Real.add_assoc, Real.add_right_neg, Real.add_zero]
      rwa [hl] at h3
    have h2 := Real.add_le_add_left hle (f.val AMSpaceElem.unit)
    have hr : f.val AMSpaceElem.unit + (f.dualNorm + -f.val AMSpaceElem.unit) = f.dualNorm := by
      rw [Real.add_comm f.dualNorm, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
    rwa [hr] at h2

end DualALElem

-- Dual AL-space M_φ^* as a BanachLattice.{u}
noncomputable abbrev dualALSpaceBL (X : BanachLattice.{u}) (φ : PosNormFunc X) : BanachLattice.{u} where
  carrier := DualALElem X φ
  zero := DualALElem.zero
  add := DualALElem.add
  neg := DualALElem.neg
  smul := DualALElem.smul
  add_comm f g := DualALElem.ext fun m => Real.add_comm (f.val m) (g.val m)
  add_assoc f g h := DualALElem.ext fun m => Real.add_assoc (f.val m) (g.val m) (h.val m)
  zero_add f := DualALElem.ext fun m => Real.zero_add (f.val m)
  add_left_neg f := DualALElem.ext fun m => Real.add_left_neg (f.val m)
  one_smul f := DualALElem.ext fun m => Real.one_mul (f.val m)
  mul_smul a b f := DualALElem.ext fun m => Real.mul_assoc a b (f.val m)
  smul_add a f g := DualALElem.ext fun m => Real.left_distrib a (f.val m) (g.val m)
  add_smul a b f := DualALElem.ext fun m => Real.right_distrib a b (f.val m)
  le := DualALElem.le
  le_refl _ _ _ := Real.le_refl _
  le_antisymm {f g} h1 h2 := DualALElem.ext fun m => by
    have hp : f.val ((amSpaceBL X φ).posPart m) = g.val ((amSpaceBL X φ).posPart m) :=
      Real.le_antisymm (h1 _ ((amSpaceBL X φ).le_sup_right m AMSpaceElem.zero))
        (h2 _ ((amSpaceBL X φ).le_sup_right m AMSpaceElem.zero))
    have hn : f.val ((amSpaceBL X φ).negPart m) = g.val ((amSpaceBL X φ).negPart m) :=
      Real.le_antisymm (h1 _ ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero))
        (h2 _ ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero))
    have hm := (amSpaceBL X φ).posPart_sub_negPart m
    rw [← hm, DualALElem.map_add, DualALElem.map_neg, DualALElem.map_add, DualALElem.map_neg, hp, hn]
  le_trans h1 h2 m hm := Real.le_trans (h1 m hm) (h2 m hm)
  add_le_add_right h g m hm := Real.add_le_add_right (h m hm) (g.val m)
  smul_nonneg ha hf m hm := by
    change 0 ≤ _ * _
    have := Real.mul_le_mul_of_nonneg_left (hf m hm) ha
    change _ * 0 ≤ _ at this
    rwa [Real.mul_zero] at this
  sup := DualALElem.sup
  le_sup_left := DualALElem.le_sup_left
  le_sup_right := DualALElem.le_sup_right
  sup_le h1 h2 := DualALElem.sup_le h1 h2
  norm := DualALElem.dualNorm
  norm_nonneg := DualALElem.dualNorm_nonneg
  norm_eq_zero {f} hf := DualALElem.ext fun m => by
    have h := DualALElem.abs_val_le_dualNorm f m
    rw [hf, Real.zero_mul] at h
    exact Real.abs_eq_zero'.mp (Real.le_antisymm h (Real.abs_nonneg _))
  norm_smul a f := by
    apply Real.le_antisymm
    · apply DualALElem.dualNorm_le_of_bound _ (Real.mul_nonneg (Real.abs_nonneg a) (DualALElem.dualNorm_nonneg f))
      intro m hm
      change Real.abs (a * f.val m) ≤ Real.abs a * f.dualNorm
      rw [Real.abs_mul]
      exact Real.mul_le_mul_of_nonneg_left (DualALElem.abs_val_le_dualNorm_of_norm_le_one f hm) (Real.abs_nonneg a)
    · by_cases ha : a = 0
      · subst ha; rw [Real.abs_zero', Real.zero_mul]; exact DualALElem.dualNorm_nonneg _
      · have hap : 0 < Real.abs a := Real.abs_pos_of_ne_zero' ha
        have hle : f.dualNorm ≤ Real.inv (Real.abs a) * (DualALElem.smul a f).dualNorm := by
          apply DualALElem.dualNorm_le_of_bound f
            (Real.mul_nonneg (Real.inv_pos hap).1 (DualALElem.dualNorm_nonneg _))
          intro m hm
          have h1 := DualALElem.abs_val_le_dualNorm_of_norm_le_one (DualALElem.smul a f) hm
          change Real.abs (a * f.val m) ≤ (DualALElem.smul a f).dualNorm at h1
          rw [Real.abs_mul] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.inv_pos hap).1
          rwa [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.abs a)),
               Real.mul_inv_cancel (Ne.symm hap.2), Real.one_mul] at h2
        have h3 := Real.mul_le_mul_of_nonneg_left hle hap.1
        rwa [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hap.2), Real.one_mul] at h3
  norm_add_le f g := by
    apply DualALElem.dualNorm_le_of_bound _ (Real.add_nonneg' (DualALElem.dualNorm_nonneg f) (DualALElem.dualNorm_nonneg g))
    intro m hm
    change Real.abs (f.val m + g.val m) ≤ f.dualNorm + g.dualNorm
    exact Real.le_trans (Real.abs_add _ _)
      (Real.add_le_add (DualALElem.abs_val_le_dualNorm_of_norm_le_one f hm)
                       (DualALElem.abs_val_le_dualNorm_of_norm_le_one g hm))
  norm_mono_abs {f g} h := by
    rw [DualALElem.dualNorm_eq_abs_unit f, DualALElem.dualNorm_eq_abs_unit g]
    exact h AMSpaceElem.unit (fun x hx => φ.map_nonneg hx)
  complete s hs := by
    have hcauchy : ∀ m : AMSpaceElem X φ, ∀ eps : Real, 0 < eps →
        ∃ N : Nat, ∀ j k, N ≤ j → N ≤ k → Real.abs ((s j).val m - (s k).val m) ≤ eps := by
      intro m eps heps
      by_cases hm : m.amNorm = 0
      · have hm0 : m = AMSpaceElem.zero := (amSpaceBL X φ).norm_eq_zero hm
        refine ⟨0, fun j k _ _ => ?_⟩
        rw [hm0, (s j).map_zero, (s k).map_zero]
        change Real.abs (0 + -0) ≤ eps
        rw [Real.neg_zero, Real.add_zero, Real.abs_zero']; exact heps.1
      · have hmp : 0 < m.amNorm := ⟨AMSpaceElem.amNorm_nonneg m, Ne.symm hm⟩
        rcases hs (eps * Real.inv m.amNorm) (Real.mul_pos heps (Real.inv_pos hmp)) with ⟨N, hN⟩
        refine ⟨N, fun j k hj hk => ?_⟩
        have h1 := DualALElem.abs_val_le_dualNorm (DualALElem.add (s j) (DualALElem.neg (s k))) m
        have h2 := hN j k hj hk
        calc Real.abs ((s j).val m - (s k).val m)
            ≤ (DualALElem.add (s j) (DualALElem.neg (s k))).dualNorm * m.amNorm := h1
          _ ≤ (eps * Real.inv m.amNorm) * m.amNorm := Real.mul_le_mul_of_nonneg_right h2 hmp.1
          _ = eps := by rw [Real.mul_assoc, Real.mul_comm (Real.inv m.amNorm), Real.mul_inv_cancel hm, Real.mul_one]
    have hlim : ∀ m : AMSpaceElem X φ, ∃ L : Real, ∀ eps : Real, 0 < eps →
        ∃ N : Nat, ∀ n, N ≤ n → Real.abs ((s n).val m - L) ≤ eps :=
      fun m => real_cauchy_converges (fun n => (s n).val m) (hcauchy m)
    let fval : AMSpaceElem X φ → Real := fun m => Classical.choose (hlim m)
    have hfval : ∀ m eps, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n → Real.abs ((s n).val m - fval m) ≤ eps :=
      fun m => Classical.choose_spec (hlim m)
    have hf_add : ∀ m1 m2, fval (AMSpaceElem.add m1 m2) = fval m1 + fval m2 := by
      intro m1 m2
      have habs : Real.abs (fval (AMSpaceElem.add m1 m2) - (fval m1 + fval m2)) ≤ 0 := by
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rw [Real.zero_add]
        have h3 : (0 : Real) < Real.ofNat 3 := by
          have : Real.ofNat 3 = Real.ofNat 2 + 1 := Real.ofNat_succ 2
          rw [this]; exact Real.add_pos_of_nonneg_of_pos' Real.zero_lt_two'.1 Real.zero_lt_one
        let e3 := eps * Real.inv (Real.ofNat 3)
        have he3 : 0 < e3 := Real.mul_pos heps (Real.inv_pos h3)
        rcases hfval (AMSpaceElem.add m1 m2) e3 he3 with ⟨N0, hN0⟩
        rcases hfval m1 e3 he3 with ⟨N1, hN1⟩
        rcases hfval m2 e3 he3 with ⟨N2, hN2⟩
        let N := Nat.max N0 (Nat.max N1 N2)
        have h0 := hN0 N (Nat.le_max_left _ _)
        have h1 := hN1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have h2 := hN2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        have hsplit : fval (AMSpaceElem.add m1 m2) - (fval m1 + fval m2) =
            (-((s N).val (AMSpaceElem.add m1 m2) - fval (AMSpaceElem.add m1 m2))) +
            (((s N).val m1 - fval m1) + ((s N).val m2 - fval m2)) := by
          rw [(s N).map_add]
          let x1 := (s N).val m1
          let x2 := (s N).val m2
          let y0 := fval (AMSpaceElem.add m1 m2)
          let y1 := fval m1
          let y2 := fval m2
          change y0 + -(y1 + y2) = -(x1 + x2 + -y0) + ((x1 + -y1) + (x2 + -y2))
          rw [Real.neg_add, Real.neg_add, Real.neg_neg, Real.neg_add]
          have hcancel : (-x1 + -x2) + ((x1 + -y1) + (x2 + -y2)) = -y1 + -y2 := by
            calc (-x1 + -x2) + ((x1 + -y1) + (x2 + -y2))
                = (-x1 + (x1 + -y1)) + (-x2 + (x2 + -y2)) := by
                  rw [Real.add_assoc (-x1), Real.add_comm (-x2) ((x1 + -y1) + (x2 + -y2)),
                      Real.add_assoc (x1 + -y1), Real.add_comm (x2 + -y2) (-x2),
                      ← Real.add_assoc (-x1) (x1 + -y1)]
              _ = -y1 + -y2 := by
                  rw [← Real.add_assoc (-x1), Real.add_left_neg, Real.zero_add,
                      ← Real.add_assoc (-x2), Real.add_left_neg, Real.zero_add]
          rw [Real.add_comm (-x1 + -x2) y0, Real.add_assoc y0, hcancel]
        rw [hsplit]
        calc Real.abs (-( (s N).val (AMSpaceElem.add m1 m2) - fval (AMSpaceElem.add m1 m2) ) +
              (((s N).val m1 - fval m1) + ((s N).val m2 - fval m2)))
            ≤ Real.abs (-((s N).val (AMSpaceElem.add m1 m2) - fval (AMSpaceElem.add m1 m2))) +
              Real.abs (((s N).val m1 - fval m1) + ((s N).val m2 - fval m2)) := Real.abs_add _ _
          _ ≤ e3 + (e3 + e3) := by
              rw [Real.abs_neg]
              exact Real.add_le_add h0 (Real.le_trans (Real.abs_add _ _) (Real.add_le_add h1 h2))
          _ = eps := by
              dsimp only [e3]
              rw [← Real.add_assoc, ← Real.left_distrib, ← Real.left_distrib]
              have hinv3 : (Real.inv (Real.ofNat 3) + Real.inv (Real.ofNat 3)) + Real.inv (Real.ofNat 3) = 1 := by
                have h1 : (Real.inv (Real.ofNat 3) + Real.inv (Real.ofNat 3)) + Real.inv (Real.ofNat 3) =
                    Real.ofNat 3 * Real.inv (Real.ofNat 3) := by
                  have h3eq : Real.ofNat 3 = (1 + 1) + 1 := by
                    rw [Real.ofNat_succ 2]; exact congrArg (· + 1) Real.two_eq_one_add_one'
                  rw [h3eq, Real.right_distrib, Real.right_distrib, Real.one_mul]
                rw [h1, Real.mul_inv_cancel (Ne.symm h3.2)]
              rw [hinv3, Real.mul_one]
      have h0 := Real.abs_eq_zero'.mp (Real.le_antisymm habs (Real.abs_nonneg _))
      have h1 := congrArg (· + (fval m1 + fval m2)) h0
      change (fval (AMSpaceElem.add m1 m2) + -(fval m1 + fval m2)) + (fval m1 + fval m2) = 0 + (fval m1 + fval m2) at h1
      rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at h1
    have hf_smul : ∀ a m, fval (AMSpaceElem.smul a m) = a * fval m := by
      intro a m
      have habs : Real.abs (fval (AMSpaceElem.smul a m) - a * fval m) ≤ 0 := by
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rw [Real.zero_add]
        let half := eps * Real.inv 2
        have hhalf : 0 < half := Real.mul_pos heps (Real.inv_pos Real.zero_lt_two')
        have ha1 : 0 < Real.abs a + 1 := Real.add_pos_of_nonneg_of_pos' (Real.abs_nonneg a) Real.zero_lt_one
        rcases hfval (AMSpaceElem.smul a m) half hhalf with ⟨N1, hN1⟩
        rcases hfval m (half * Real.inv (Real.abs a + 1)) (Real.mul_pos hhalf (Real.inv_pos ha1)) with ⟨N2, hN2⟩
        let N := Nat.max N1 N2
        have h1 := hN1 N (Nat.le_max_left _ _)
        have h2 := hN2 N (Nat.le_max_right _ _)
        have hsplit : fval (AMSpaceElem.smul a m) - a * fval m =
            -((s N).val (AMSpaceElem.smul a m) - fval (AMSpaceElem.smul a m)) +
            a * ((s N).val m - fval m) := by
          rw [(s N).map_smul]
          change fval (AMSpaceElem.smul a m) + -(a * fval m) =
            -(a * (s N).val m + -fval (AMSpaceElem.smul a m)) + a * ((s N).val m + -fval m)
          rw [Real.neg_add, Real.neg_neg, Real.left_distrib, Real.mul_neg,
              Real.add_comm (-(a * (s N).val m)), Real.add_assoc (fval (AMSpaceElem.smul a m)),
              ← Real.add_assoc (-(a * (s N).val m)), Real.add_left_neg, Real.zero_add]
        rw [hsplit]
        calc Real.abs (-((s N).val (AMSpaceElem.smul a m) - fval (AMSpaceElem.smul a m)) +
              a * ((s N).val m - fval m))
            ≤ Real.abs (-((s N).val (AMSpaceElem.smul a m) - fval (AMSpaceElem.smul a m))) +
              Real.abs (a * ((s N).val m - fval m)) := Real.abs_add _ _
          _ = Real.abs ((s N).val (AMSpaceElem.smul a m) - fval (AMSpaceElem.smul a m)) +
              Real.abs a * Real.abs ((s N).val m - fval m) := by rw [Real.abs_neg, Real.abs_mul]
          _ ≤ half + Real.abs a * (half * Real.inv (Real.abs a + 1)) :=
              Real.add_le_add h1 (Real.mul_le_mul_of_nonneg_left h2 (Real.abs_nonneg a))
          _ ≤ half + half := by
              apply Real.add_le_add_left
              have hle1 : Real.abs a * Real.inv (Real.abs a + 1) ≤ 1 := by
                have := Real.mul_le_mul_of_nonneg_right
                  (by have := Real.add_le_add_left Real.zero_le_one' (Real.abs a); rwa [Real.add_zero] at this)
                  (Real.inv_pos ha1).1
                rwa [Real.mul_inv_cancel (Ne.symm ha1.2)] at this
              calc Real.abs a * (half * Real.inv (Real.abs a + 1))
                  = half * (Real.abs a * Real.inv (Real.abs a + 1)) := by
                    rw [← Real.mul_assoc, Real.mul_comm (Real.abs a) half, Real.mul_assoc]
                _ ≤ half * 1 := Real.mul_le_mul_of_nonneg_left hle1 hhalf.1
                _ = half := Real.mul_one half
          _ = eps := by
              dsimp only [half]
              rw [← Real.left_distrib, ← Real.one_mul (Real.inv 2), ← Real.right_distrib,
                  ← Real.two_eq_one_add_one', Real.mul_inv_cancel (Ne.symm Real.zero_lt_two'.2), Real.mul_one]
      have h0 := Real.abs_eq_zero'.mp (Real.le_antisymm habs (Real.abs_nonneg _))
      have h1 := congrArg (· + a * fval m) h0
      change (fval (AMSpaceElem.smul a m) + -(a * fval m)) + a * fval m = 0 + a * fval m at h1
      rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at h1
    rcases hs 1 Real.zero_lt_one with ⟨N0, hN0⟩
    have hf_bdd : ∃ C : Real, 0 ≤ C ∧ ∀ m : AMSpaceElem X φ, Real.abs (fval m) ≤ C * m.amNorm := by
      refine ⟨(s N0).dualNorm + 1, Real.add_nonneg' (DualALElem.dualNorm_nonneg _) Real.zero_le_one', fun m => ?_⟩
      apply Real.le_of_forall_pos_le_add; intro eps heps
      rcases hfval m eps heps with ⟨N1, hN1⟩
      let N := Nat.max N0 N1
      have hdiff : Real.abs ((s N).val m - fval m) ≤ eps := hN1 N (Nat.le_max_right _ _)
      have hsN : Real.abs ((s N).val m) ≤ ((s N0).dualNorm + 1) * m.amNorm := by
        have h1 := DualALElem.abs_val_le_dualNorm (s N) m
        have h2 : (s N).dualNorm ≤ (s N0).dualNorm + 1 := by
          have h3 := hN0 N N0 (Nat.le_max_left _ _) (Nat.le_refl N0)
          have h4 : (s N).dualNorm ≤ (DualALElem.add (s N) (DualALElem.neg (s N0))).dualNorm + (s N0).dualNorm := by
            apply DualALElem.dualNorm_le_of_bound _
              (Real.add_nonneg' (DualALElem.dualNorm_nonneg _) (DualALElem.dualNorm_nonneg _))
            intro u hu
            have heq : (s N).val u = (DualALElem.add (s N) (DualALElem.neg (s N0))).val u + (s N0).val u := by
              change (s N).val u = ((s N).val u + -(s N0).val u) + (s N0).val u
              rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
            rw [heq]
            exact Real.le_trans (Real.abs_add _ _)
              (Real.add_le_add (DualALElem.abs_val_le_dualNorm_of_norm_le_one (DualALElem.add (s N) (DualALElem.neg (s N0))) hu)
                               (DualALElem.abs_val_le_dualNorm_of_norm_le_one (s N0) hu))
          rw [Real.add_comm (s N0).dualNorm 1]
          exact Real.le_trans h4 (Real.add_le_add_right h3 _)
        exact Real.le_trans h1 (Real.mul_le_mul_of_nonneg_right h2 (AMSpaceElem.amNorm_nonneg m))
      have htri : Real.abs (fval m) ≤ Real.abs ((s N).val m) + Real.abs ((s N).val m - fval m) := by
        have heq : fval m = (s N).val m + -((s N).val m - fval m) := by
          change fval m = (s N).val m + -((s N).val m + -fval m)
          rw [Real.neg_add, Real.neg_neg, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
        have hstep := Real.abs_add ((s N).val m) (-((s N).val m - fval m))
        rw [Real.abs_neg, ← heq] at hstep
        exact hstep
      exact Real.le_trans htri (Real.add_le_add hsN hdiff)
    let f : DualALElem X φ := ⟨fval, hf_add, hf_smul, hf_bdd⟩
    refine ⟨f, fun eps heps => ?_⟩
    rcases hs eps heps with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    apply DualALElem.dualNorm_le_of_bound _ heps.1
    intro m hm
    apply Real.le_of_forall_pos_le_add; intro delta hdelta
    rcases hfval m delta hdelta with ⟨N1, hN1⟩
    let k := Nat.max N N1
    have hnk : Real.abs ((s n).val m - (s k).val m) ≤ eps := by
      have h1 := DualALElem.abs_val_le_dualNorm (DualALElem.add (s n) (DualALElem.neg (s k))) m
      calc Real.abs ((s n).val m - (s k).val m)
          ≤ (DualALElem.add (s n) (DualALElem.neg (s k))).dualNorm * m.amNorm := h1
        _ ≤ eps * m.amNorm := Real.mul_le_mul_of_nonneg_right (hN n k hn (Nat.le_max_left _ _)) (AMSpaceElem.amNorm_nonneg m)
        _ ≤ eps * 1 := Real.mul_le_mul_of_nonneg_left hm heps.1
        _ = eps := Real.mul_one eps
    have hkf : Real.abs ((s k).val m - fval m) ≤ delta := hN1 k (Nat.le_max_right _ _)
    have hsplit : (s n).val m - fval m = ((s n).val m - (s k).val m) + ((s k).val m - fval m) := by
      change (s n).val m + -fval m = ((s n).val m + -(s k).val m) + ((s k).val m + -fval m)
      rw [Real.add_assoc ((s n).val m), ← Real.add_assoc (-(s k).val m), Real.add_left_neg, Real.zero_add]
    change Real.abs ((s n).val m - fval m) ≤ eps + delta
    rw [hsplit]
    exact Real.le_trans (Real.abs_add _ _) (Real.add_le_add hnk hkf)

-- Evaluation embedding ι_φ : X → M_φ^*
def evalEmbed (x : X.carrier) : DualALElem X φ where
  val m := m.toFun x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bounded := ⟨φ.toFun (X.abs x), φ.map_nonneg (X.abs_nonneg x), fun m => by
    have h1 := le_amNorm_smul_unit' ((amSpaceBL X φ).abs m)
    have hnorm : ((amSpaceBL X φ).abs m).amNorm = m.amNorm := (amSpaceBL X φ).norm_abs m
    rw [hnorm] at h1
    have h2 := h1 (X.abs x) (X.abs_nonneg x)
    have hpos : m.toFun (X.posPart x) ≤ ((amSpaceBL X φ).abs m).toFun (X.posPart x) :=
      ((amSpaceBL X φ).le_sup_left m (AMSpaceElem.neg m)) (X.posPart x) (X.le_sup_right x X.zero)
    have hneg : -m.toFun (X.negPart x) ≤ ((amSpaceBL X φ).abs m).toFun (X.negPart x) :=
      ((amSpaceBL X φ).le_sup_right m (AMSpaceElem.neg m)) (X.negPart x) (X.le_sup_right (X.neg x) X.zero)
    have hpos' : -m.toFun (X.posPart x) ≤ ((amSpaceBL X φ).abs m).toFun (X.posPart x) :=
      ((amSpaceBL X φ).le_sup_right m (AMSpaceElem.neg m)) (X.posPart x) (X.le_sup_right x X.zero)
    have hneg' : m.toFun (X.negPart x) ≤ ((amSpaceBL X φ).abs m).toFun (X.negPart x) :=
      ((amSpaceBL X φ).le_sup_left m (AMSpaceElem.neg m)) (X.negPart x) (X.le_sup_right (X.neg x) X.zero)
    have hx := X.posPart_sub_negPart x
    have habs_x := X.posPart_add_negPart x
    rw [Real.abs_le, Real.mul_comm]
    constructor
    · have hle : -m.toFun x ≤ m.amNorm * φ.toFun (X.abs x) := by
        have heq : -m.toFun x = -m.toFun (X.posPart x) + m.toFun (X.negPart x) := by
          have := congrArg (fun u => -m.toFun u) hx
          rw [m.map_add, m.map_neg, Real.neg_add, Real.neg_neg] at this; exact this.symm
        rw [heq]
        calc -m.toFun (X.posPart x) + m.toFun (X.negPart x)
            ≤ ((amSpaceBL X φ).abs m).toFun (X.posPart x) + ((amSpaceBL X φ).abs m).toFun (X.negPart x) :=
              Real.add_le_add hpos' hneg'
          _ = ((amSpaceBL X φ).abs m).toFun (X.abs x) := by
              rw [← ((amSpaceBL X φ).abs m).map_add, habs_x]
          _ ≤ m.amNorm * φ.toFun (X.abs x) := h2
      have := Real.neg_le_neg hle; rwa [Real.neg_neg] at this
    · have heq : m.toFun x = m.toFun (X.posPart x) + -m.toFun (X.negPart x) := by
        have := congrArg m.toFun hx
        rw [m.map_add, m.map_neg] at this; exact this.symm
      rw [heq]
      calc m.toFun (X.posPart x) + -m.toFun (X.negPart x)
          ≤ ((amSpaceBL X φ).abs m).toFun (X.posPart x) + ((amSpaceBL X φ).abs m).toFun (X.negPart x) :=
            Real.add_le_add hpos hneg
        _ = ((amSpaceBL X φ).abs m).toFun (X.abs x) := by
            rw [← ((amSpaceBL X φ).abs m).map_add, habs_x]
        _ ≤ m.amNorm * φ.toFun (X.abs x) := h2⟩

theorem evalEmbed_add (x y : X.carrier) :
    evalEmbed (φ := φ) (X.add x y) = DualALElem.add (evalEmbed x) (evalEmbed y) :=
  DualALElem.ext fun m => m.map_add x y

theorem evalEmbed_smul (a : Real) (x : X.carrier) :
    evalEmbed (φ := φ) (X.smul a x) = DualALElem.smul a (evalEmbed x) :=
  DualALElem.ext fun m => m.map_smul a x

-- evalEmbed preserves positive parts (via Hahn-Banach on q(y) = m(y^+))
theorem evalEmbed_posPart (x : X.carrier) :
    DualALElem.posPart (evalEmbed (φ := φ) x) = evalEmbed (X.posPart x) := by
  have heq_nonneg : ∀ m : AMSpaceElem X φ, AMSpaceElem.le AMSpaceElem.zero m →
      (DualALElem.posPart (evalEmbed (φ := φ) x)).val m = (evalEmbed (φ := φ) (X.posPart x)).val m := by
    intro m hm
    rw [DualALElem.posPart_val_of_nonneg _ hm]
    apply Real.le_antisymm
    · apply DualALElem.posPartPos_le; intro u hu0 hum
      change u.toFun x ≤ m.toFun (X.posPart x)
      have h1 : u.toFun x ≤ u.toFun (X.posPart x) := by
        have hdiff : X.le X.zero (X.add (X.posPart x) (X.neg x)) := by
          have := X.add_le_add_right (X.le_sup_left x X.zero) (X.neg x)
          rwa [X.toRealVecSpace.add_right_neg] at this
        have h0 := hu0 _ hdiff
        change 0 ≤ u.toFun (X.add (X.posPart x) (X.neg x)) at h0
        rw [u.map_add, u.map_neg] at h0
        have := Real.add_le_add_right h0 (u.toFun x)
        rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
      exact Real.le_trans h1 (hum (X.posPart x) (X.le_sup_right x X.zero))
    · -- Hahn-Banach on q(y) = m(y^+) extending l0(t x) = t * m(x^+)
      let q : Sublinear X.toRealVecSpace := {
        toFun := fun y => m.toFun (X.posPart y)
        add_le := fun y1 y2 => by
          have hle : X.le (X.posPart (X.add y1 y2)) (X.add (X.posPart y1) (X.posPart y2)) :=
            X.sup_le (X.add_le_add (X.le_sup_left _ _) (X.le_sup_left _ _))
              (by have := X.add_le_add (X.le_sup_right y1 X.zero) (X.le_sup_right y2 X.zero)
                  rwa [X.zero_add] at this)
          have hdiff : X.le X.zero (X.add (X.add (X.posPart y1) (X.posPart y2)) (X.neg (X.posPart (X.add y1 y2)))) := by
            have := X.add_le_add_right hle (X.neg (X.posPart (X.add y1 y2)))
            rwa [X.toRealVecSpace.add_right_neg] at this
          have h0 := hm _ hdiff
          change 0 ≤ m.toFun (X.add (X.add (X.posPart y1) (X.posPart y2)) (X.neg (X.posPart (X.add y1 y2)))) at h0
          rw [m.map_add, m.map_add, m.map_neg] at h0
          have := Real.add_le_add_right h0 (m.toFun (X.posPart (X.add y1 y2)))
          rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
        pos_smul := fun a y ha => by
          have hpy : X.posPart (X.smul a y) = X.smul a (X.posPart y) := by
            by_cases ha0 : a = 0
            · subst ha0
              rw [X.toRealVecSpace.zero_smul, X.toRealVecSpace.zero_smul]
              exact X.le_antisymm (X.sup_le (X.le_refl _) (X.le_refl _)) (X.le_sup_right _ _)
            · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
              apply X.le_antisymm
              · exact X.sup_le (X.smul_le_smul_of_nonneg ha (X.le_sup_left _ _))
                  (X.smul_nonneg ha (X.le_sup_right _ _))
              · have h1 := X.smul_le_smul_of_nonneg (Real.inv_pos hap).1 (X.le_sup_left (X.smul a y) X.zero)
                rw [← X.mul_smul, Real.mul_comm (Real.inv a), Real.mul_inv_cancel ha0, X.one_smul] at h1
                have h2 := X.sup_le h1 (X.smul_nonneg (Real.inv_pos hap).1 (X.le_sup_right _ _))
                have h3 := X.smul_le_smul_of_nonneg ha h2
                rwa [← X.mul_smul, Real.mul_inv_cancel ha0, X.one_smul] at h3
          rw [hpy, m.map_smul]
      }
      let W : Subspace X.toRealVecSpace := {
        mem := fun y => ∃ t : Real, y = X.smul t x
        zero_mem := ⟨0, (X.toRealVecSpace.zero_smul x).symm⟩
        add_mem := fun ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [h1, h2, X.add_smul]⟩
        smul_mem := fun a _ ⟨t, h⟩ => ⟨a * t, by rw [h, X.mul_smul]⟩
      }
      by_cases hx0 : x = X.zero
      · subst hx0
        have hp0 : X.posPart X.zero = X.zero :=
          X.le_antisymm (X.sup_le (X.le_refl _) (X.le_refl _)) (X.le_sup_right _ _)
        rw [hp0]; change m.toFun X.zero ≤ _
        rw [m.map_zero]; exact DualALElem.posPartPos_nonneg _ hm
      · have huniq : ∀ t1 t2 : Real, X.smul t1 x = X.smul t2 x → t1 = t2 := by
          intro t1 t2 heq
          have hdiff : X.smul (t1 - t2) x = X.zero := by
            change X.smul (t1 + -t2) x = X.zero
            rw [X.add_smul, heq, ← X.add_smul, Real.add_right_neg, X.toRealVecSpace.zero_smul]
          have hnorm := X.norm_smul (t1 - t2) x
          rw [hdiff, X.norm_zero] at hnorm
          have hxn : X.norm x ≠ 0 := fun h => hx0 (X.norm_eq_zero h)
          have habs0 : Real.abs (t1 - t2) = 0 := by
            by_cases h : Real.abs (t1 - t2) = 0
            · exact h
            · exfalso
              have hpos : 0 < Real.abs (t1 - t2) := ⟨Real.abs_nonneg _, Ne.symm h⟩
              have := Real.mul_pos hpos ⟨X.norm_nonneg x, Ne.symm hxn⟩
              exact this.2 hnorm
          have h0 := Real.abs_eq_zero'.mp habs0
          have h1 := congrArg (· + t2) h0
          change (t1 + -t2) + t2 = 0 + t2 at h1
          rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at h1
        let f0 : X.carrier → Real := fun y =>
          if h : W.mem y then Classical.choose h * m.toFun (X.posPart x) else 0
        have hf0_smul : ∀ t : Real, f0 (X.smul t x) = t * m.toFun (X.posPart x) := by
          intro t
          have hmem : W.mem (X.smul t x) := ⟨t, rfl⟩
          dsimp only [f0]; rw [dite_eq_left hmem]
          rw [huniq _ t (Classical.choose_spec hmem).symm]
        rcases hahn_banach q W f0
          (fun {y1 y2} ⟨t1, h1⟩ ⟨t2, h2⟩ => by
            rw [h1, h2, ← X.add_smul, hf0_smul, hf0_smul, hf0_smul, Real.right_distrib])
          (fun a {y} ⟨t, h⟩ => by
            rw [h, ← X.mul_smul, hf0_smul, hf0_smul, Real.mul_assoc])
          (fun {y} ⟨t, h⟩ => by
            rw [h, hf0_smul]
            rcases Real.lt_or_ge t 0 with ht | ht
            · have hle0 : t * m.toFun (X.posPart x) ≤ 0 := by
                have := Real.mul_le_mul_of_nonneg_right ht.1 (hm (X.posPart x) (X.le_sup_right x X.zero))
                rwa [Real.zero_mul] at this
              exact Real.le_trans hle0 (hm _ (X.le_sup_right _ _))
            · change t * m.toFun (X.posPart x) ≤ q.toFun (X.smul t x)
              rw [q.pos_smul t x ht]; exact Real.le_refl _)
          with ⟨uval, hu_add, hu_smul, hu_le, hu_ext⟩
        have hu_nonneg : ∀ y, X.le X.zero y → 0 ≤ uval y := by
          intro y hy
          have hneg_pos : X.posPart (X.neg y) = X.zero := by
            have hny : X.le (X.neg y) X.zero := by
              have := X.neg_le_neg hy; rwa [X.neg_zero] at this
            exact X.le_antisymm (X.sup_le hny (X.le_refl _)) (X.le_sup_right _ _)
          have h1 := hu_le (X.neg y)
          change uval (X.neg y) ≤ m.toFun (X.posPart (X.neg y)) at h1
          rw [hneg_pos, m.map_zero, X.toRealVecSpace.neg_eq_neg_one_smul, hu_smul, Real.neg_mul, Real.one_mul] at h1
          have := Real.neg_le_neg h1; rwa [Real.neg_neg, Real.neg_zero] at this
        have hu_le_m : ∀ y, X.le X.zero y → uval y ≤ m.toFun y := by
          intro y hy
          have hpy : X.posPart y = y := X.le_antisymm (X.sup_le (X.le_refl _) hy) (X.le_sup_left _ _)
          have h1 := hu_le y
          change uval y ≤ m.toFun (X.posPart y) at h1
          rwa [hpy] at h1
        have hu_bdd : ∃ C : Real, 0 ≤ C ∧ ∀ y, X.le X.zero y → Real.abs (uval y) ≤ C * φ.toFun y := by
          rcases m.dom_bound with ⟨C, hC, hmC⟩
          exact ⟨C, hC, fun y hy => by
            rw [Real.abs_of_nonneg (hu_nonneg y hy)]
            exact Real.le_trans (hu_le_m y hy) (Real.le_trans (Real.le_abs_self _) (hmC y hy))⟩
        let u : AMSpaceElem X φ := ⟨uval, hu_add, hu_smul, hu_bdd⟩
        have hux : u.toFun x = m.toFun (X.posPart x) := by
          have h1 := hu_ext x ⟨1, (X.one_smul x).symm⟩
          have h2 : f0 x = m.toFun (X.posPart x) := by
            have := hf0_smul 1; rwa [X.one_smul, Real.one_mul] at this
          exact h1.trans h2
        change m.toFun (X.posPart x) ≤ DualALElem.posPartPos (evalEmbed x) m hm
        rw [← hux]
        exact DualALElem.le_posPartPos (evalEmbed x) hm (u := u) hu_nonneg hu_le_m
  apply DualALElem.ext; intro m
  have hm := (amSpaceBL X φ).posPart_sub_negPart m
  have hp_eq := heq_nonneg ((amSpaceBL X φ).posPart m) ((amSpaceBL X φ).le_sup_right m AMSpaceElem.zero)
  have hn_eq := heq_nonneg ((amSpaceBL X φ).negPart m) ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg m) AMSpaceElem.zero)
  rw [← hm, DualALElem.map_add, DualALElem.map_neg, DualALElem.map_add, DualALElem.map_neg, hp_eq, hn_eq]

theorem evalEmbed_sup (x y : X.carrier) :
    evalEmbed (φ := φ) (X.sup x y) = DualALElem.sup (evalEmbed x) (evalEmbed y) := by
  have hsup : X.sup x y = X.add x (X.posPart (X.add y (X.neg x))) := by
    apply X.le_antisymm
    · apply X.sup_le
      · have := X.add_le_add_left (X.le_sup_right (X.add y (X.neg x)) X.zero) x
        rwa [X.toRealVecSpace.add_zero] at this
      · have h1 := X.add_le_add_left (X.le_sup_left (X.add y (X.neg x)) X.zero) x
        have h2 : X.add x (X.add y (X.neg x)) = y := by
          rw [X.add_comm y, ← X.add_assoc, X.toRealVecSpace.add_right_neg, X.zero_add]
        rw [h2] at h1; exact h1
    · have h1 : X.le (X.posPart (X.add y (X.neg x))) (X.add (X.sup x y) (X.neg x)) := by
        apply X.sup_le
        · exact X.add_le_add_right (X.le_sup_right x y) (X.neg x)
        · have := X.add_le_add_right (X.le_sup_left x y) (X.neg x)
          rwa [X.toRealVecSpace.add_right_neg] at this
      have h2 := X.add_le_add_left h1 x
      have h3 : X.add x (X.add (X.sup x y) (X.neg x)) = X.sup x y := by
        rw [X.add_comm (X.sup x y), ← X.add_assoc, X.toRealVecSpace.add_right_neg, X.zero_add]
      rw [h3] at h2; exact h2
  rw [hsup, evalEmbed_add, ← evalEmbed_posPart, evalEmbed_add]
  have hneg : evalEmbed (φ := φ) (X.neg x) = DualALElem.neg (evalEmbed x) :=
    DualALElem.ext fun m => by change m.toFun (X.neg x) = -m.toFun x; exact m.map_neg x
  rw [hneg]; rfl

theorem evalEmbed_norm (x : X.carrier) :
    (evalEmbed (φ := φ) x).dualNorm = φ.toFun (X.abs x) := by
  rw [DualALElem.dualNorm_eq_abs_unit]
  have hneg : DualALElem.neg (evalEmbed (φ := φ) x) = evalEmbed (X.neg x) :=
    DualALElem.ext fun m => by change -m.toFun x = m.toFun (X.neg x); exact (m.map_neg x).symm
  rw [hneg, ← evalEmbed_sup]
  rfl

-- ============================================================================
-- LOTZ'S 1-INJECTIVITY THEOREM FOR DUAL AL-SPACES M_φ^*
-- ============================================================================

section LotzInjectivity

universe v

-- Helper: bandProj on the unit is the identity
theorem bandProj_unit_id {X : BanachLattice.{u}} {φ : PosNormFunc X} (n : AMSpaceElem X φ) :
    bandProj AMSpaceElem.unit (unit_isComp (X := X) (φ := φ)).1 n = n := by
  have he0 := (unit_isComp (X := X) (φ := φ)).1
  have hpos : ∀ {w : AMSpaceElem X φ}, AMSpaceElem.le AMSpaceElem.zero w →
      bandProj AMSpaceElem.unit he0 w = w := by
    intro w hw
    apply (amSpaceBL X φ).le_antisymm (bandProj_le_self AMSpaceElem.unit he0 hw)
    rw [bandProj_of_nonneg AMSpaceElem.unit he0 hw]
    rcases Real.exists_nat_gt w.amNorm with ⟨N, hN⟩
    have hw_le : AMSpaceElem.le w (AMSpaceElem.smul (Real.ofNat N) AMSpaceElem.unit) :=
      (amSpaceBL X φ).le_trans (le_amNorm_smul_unit' w) (fun x hx => by
        change w.amNorm * φ.toFun x ≤ Real.ofNat N * φ.toFun x
        exact Real.mul_le_mul_of_nonneg_right hN.1 (φ.map_nonneg hx))
    have hinf : (amSpaceBL X φ).inf w (AMSpaceElem.smul (Real.ofNat N) AMSpaceElem.unit) = w :=
      (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
        ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) hw_le)
    have h1 := le_bandProjPos AMSpaceElem.unit he0 w N
    rwa [hinf] at h1
  have hn := (amSpaceBL X φ).posPart_sub_negPart n
  have hneg : bandProj AMSpaceElem.unit he0 (AMSpaceElem.neg ((amSpaceBL X φ).negPart n)) =
      AMSpaceElem.neg (bandProj AMSpaceElem.unit he0 ((amSpaceBL X φ).negPart n)) := by
    have hsm : AMSpaceElem.neg ((amSpaceBL X φ).negPart n) = AMSpaceElem.smul (-1) ((amSpaceBL X φ).negPart n) :=
      (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have h1 := congrArg (bandProj AMSpaceElem.unit he0) hn
  rw [← h1]
  change bandProj AMSpaceElem.unit he0 (AMSpaceElem.add ((amSpaceBL X φ).posPart n) (AMSpaceElem.neg ((amSpaceBL X φ).negPart n))) = n
  have hp1 : bandProj AMSpaceElem.unit he0 ((amSpaceBL X φ).posPart n) = (amSpaceBL X φ).posPart n :=
    hpos ((amSpaceBL X φ).le_sup_right n AMSpaceElem.zero)
  have hn1 : bandProj AMSpaceElem.unit he0 ((amSpaceBL X φ).negPart n) = (amSpaceBL X φ).negPart n :=
    hpos ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg n) AMSpaceElem.zero)
  rw [bandProj_add, hneg, hp1, hn1]
  exact hn

noncomputable def compProj {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (c n : AMSpaceElem X φ) : AMSpaceElem X φ :=
  if h : AMSpaceElem.le AMSpaceElem.zero c then bandProj c h n else AMSpaceElem.zero

theorem compProj_eq {X : BanachLattice.{u}} {φ : PosNormFunc X}
    {c : AMSpaceElem X φ} (hc : AMSpaceElem.le AMSpaceElem.zero c) (n : AMSpaceElem X φ) :
    compProj c n = bandProj c hc n := by
  dsimp only [compProj]; exact dite_eq_left hc

theorem compProj_zero {X : BanachLattice.{u}} {φ : PosNormFunc X} (n : AMSpaceElem X φ) :
    compProj (X := X) (φ := φ) AMSpaceElem.zero n = AMSpaceElem.zero := by
  rw [compProj_eq ((amSpaceBL X φ).le_refl _)]
  have hdisj : (amSpaceBL X φ).inf AMSpaceElem.zero ((amSpaceBL X φ).posPart n) = AMSpaceElem.zero :=
    (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
      ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_sup_right _ _))
  have hdisj2 : (amSpaceBL X φ).inf AMSpaceElem.zero ((amSpaceBL X φ).negPart n) = AMSpaceElem.zero :=
    (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
      ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_sup_right _ _))
  have hneg : bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) (AMSpaceElem.neg ((amSpaceBL X φ).negPart n)) =
      AMSpaceElem.neg (bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).negPart n)) := by
    have hsm : AMSpaceElem.neg ((amSpaceBL X φ).negPart n) = AMSpaceElem.smul (-1) ((amSpaceBL X φ).negPart n) :=
      (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _
    rw [hsm, bandProj_smul]; exact ((amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul _).symm
  have hn := (amSpaceBL X φ).posPart_sub_negPart n
  have h1 := congrArg (bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _)) hn
  rw [← h1]
  change bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _)
    (AMSpaceElem.add ((amSpaceBL X φ).posPart n) (AMSpaceElem.neg ((amSpaceBL X φ).negPart n))) = AMSpaceElem.zero
  have hp0 : bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).posPart n) = AMSpaceElem.zero :=
    bandProj_of_disjoint AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_sup_right n AMSpaceElem.zero) hdisj
  have hn0 : bandProj AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).negPart n) = AMSpaceElem.zero :=
    bandProj_of_disjoint AMSpaceElem.zero ((amSpaceBL X φ).le_refl _) ((amSpaceBL X φ).le_sup_right (AMSpaceElem.neg n) AMSpaceElem.zero) hdisj2
  rw [bandProj_add, hneg, hp0, hn0]
  change (amSpaceBL X φ).add (amSpaceBL X φ).zero ((amSpaceBL X φ).neg (amSpaceBL X φ).zero) = (amSpaceBL X φ).zero
  rw [(amSpaceBL X φ).neg_zero, (amSpaceBL X φ).zero_add]

-- Sum of disjoint components summing to ≤ e decomposes any bandProj additively
theorem sumAM_compProj {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (cs : List (AMSpaceElem X φ))
    (hcomp : ∀ c, c ∈ cs → IsComp c)
    (hle : AMSpaceElem.le (sumAM cs) AMSpaceElem.unit) :
    IsComp (sumAM cs) ∧ ∀ n : AMSpaceElem X φ, compProj (sumAM cs) n = sumAM (cs.map (fun c => compProj c n)) := by
  induction cs with
  | nil =>
    refine ⟨?_, fun n => ?_⟩
    · refine ⟨(amSpaceBL X φ).le_refl _, (unit_isComp (X := X) (φ := φ)).1, ?_⟩
      apply (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
      apply (amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _)
      change (amSpaceBL X φ).le (amSpaceBL X φ).zero ((amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg (amSpaceBL X φ).zero))
      rw [(amSpaceBL X φ).neg_zero, (amSpaceBL X φ).toRealVecSpace.add_zero]
      exact (unit_isComp (X := X) (φ := φ)).1
    · exact compProj_zero n
  | cons c rest ih =>
    have hc : IsComp c := hcomp c (List.Mem.head rest)
    have hrest_comp : ∀ d, d ∈ rest → IsComp d := fun d hd => hcomp d (List.Mem.tail c hd)
    have hrest_nonneg : AMSpaceElem.le AMSpaceElem.zero (sumAM rest) := by
      clear ih hle hc hcomp
      induction rest with
      | nil => exact (amSpaceBL X φ).le_refl _
      | cons a l ihl =>
        have ha := (hrest_comp a (List.Mem.head l)).1
        have hl := ihl (fun d hd => hrest_comp d (List.Mem.tail a hd))
        have := (amSpaceBL X φ).add_le_add ha hl
        rwa [(amSpaceBL X φ).zero_add] at this
    have hrest_le : AMSpaceElem.le (sumAM rest) AMSpaceElem.unit := by
      have h1 : AMSpaceElem.le (sumAM rest) (AMSpaceElem.add c (sumAM rest)) := by
        have := (amSpaceBL X φ).add_le_add_right hc.1 (sumAM rest)
        rwa [(amSpaceBL X φ).zero_add] at this
      exact (amSpaceBL X φ).le_trans h1 hle
    rcases ih hrest_comp hrest_le with ⟨hr_comp, hr_proj⟩
    let r := sumAM rest
    have hcr0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add c r) := by
      have := (amSpaceBL X φ).add_le_add hc.1 hr_comp.1; rwa [(amSpaceBL X φ).zero_add] at this
    have hcr_le : AMSpaceElem.le (AMSpaceElem.add c r) AMSpaceElem.unit := hle
    have hsub0 : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r))) := by
      have := (amSpaceBL X φ).add_le_add_right hcr_le ((amSpaceBL X φ).neg (AMSpaceElem.add c r))
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hcr_comp : IsComp (AMSpaceElem.add c r) := by
      refine ⟨hcr0, hcr_le, ?_⟩
      apply (amSpaceBL X φ).le_antisymm _ ((amSpaceBL X φ).le_inf hcr0 hsub0)
      have hsub_le_c : AMSpaceElem.le (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r)))
          (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)) := by
        have hnr : AMSpaceElem.le (AMSpaceElem.neg r) AMSpaceElem.zero := by
          have := (amSpaceBL X φ).neg_le_neg hr_comp.1; rwa [(amSpaceBL X φ).neg_zero] at this
        have h1 : AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r)) =
            AMSpaceElem.add (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)) (AMSpaceElem.neg r) := by
          apply AMSpaceElem.ext; intro x
          change φ.toFun x + -(c.toFun x + r.toFun x) = (φ.toFun x + -c.toFun x) + -r.toFun x
          rw [Real.neg_add, ← Real.add_assoc]
        rw [h1]
        have := (amSpaceBL X φ).add_le_add_left hnr (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c))
        rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
      have hsub_le_r : AMSpaceElem.le (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r)))
          (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg r)) := by
        have hnc : AMSpaceElem.le (AMSpaceElem.neg c) AMSpaceElem.zero := by
          have := (amSpaceBL X φ).neg_le_neg hc.1; rwa [(amSpaceBL X φ).neg_zero] at this
        have h1 : AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r)) =
            AMSpaceElem.add (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg r)) (AMSpaceElem.neg c) := by
          apply AMSpaceElem.ext; intro x
          change φ.toFun x + -(c.toFun x + r.toFun x) = (φ.toFun x + -r.toFun x) + -c.toFun x
          rw [Real.neg_add, Real.add_comm (-c.toFun x), ← Real.add_assoc]
        rw [h1]
        have := (amSpaceBL X φ).add_le_add_left hnc (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg r))
        rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
      have hinf_add := (amSpaceBL X φ).inf_add_le hc.1 hr_comp.1 hsub0
      have h1 : (amSpaceBL X φ).inf c (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r))) = AMSpaceElem.zero := by
        apply (amSpaceBL X φ).le_antisymm _ ((amSpaceBL X φ).le_inf hc.1 hsub0)
        have ha : (amSpaceBL X φ).le ((amSpaceBL X φ).inf c (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r))))
            ((amSpaceBL X φ).inf c (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c))) :=
          (amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _) ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) hsub_le_c)
        rwa [hc.2.2] at ha
      have h2 : (amSpaceBL X φ).inf r (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r))) = AMSpaceElem.zero := by
        apply (amSpaceBL X φ).le_antisymm _ ((amSpaceBL X φ).le_inf hr_comp.1 hsub0)
        have ha : (amSpaceBL X φ).le ((amSpaceBL X φ).inf r (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg (AMSpaceElem.add c r))))
            ((amSpaceBL X φ).inf r (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg r))) :=
          (amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_left _ _) ((amSpaceBL X φ).le_trans ((amSpaceBL X φ).inf_le_right _ _) hsub_le_r)
        rwa [hr_comp.2.2] at ha
      rw [h1, h2, (amSpaceBL X φ).zero_add] at hinf_add
      exact hinf_add
    refine ⟨hcr_comp, fun n => ?_⟩
    change compProj (AMSpaceElem.add c r) n = AMSpaceElem.add (compProj c n) (sumAM (rest.map (fun d => compProj d n)))
    rw [← hr_proj n, compProj_eq hcr_comp.1, compProj_eq hc.1, compProj_eq hr_comp.1]
    have hsplit := comp_add_compl_proj c hc (bandProj (AMSpaceElem.add c r) hcr_comp.1 n)
    have hsplit' : bandProj (AMSpaceElem.add c r) hcr_comp.1 n =
        AMSpaceElem.add (bandProj c hc.1 (bandProj (AMSpaceElem.add c r) hcr_comp.1 n))
          (bandProj (AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c))
            (by have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c); rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this)
            (bandProj (AMSpaceElem.add c r) hcr_comp.1 n)) := hsplit.symm
    rw [hsplit']
    let compl := AMSpaceElem.add AMSpaceElem.unit (AMSpaceElem.neg c)
    have hcompl0 : AMSpaceElem.le AMSpaceElem.zero compl := by
      have := (amSpaceBL X φ).add_le_add_right hc.2.1 ((amSpaceBL X φ).neg c)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hcompl_comp : IsComp compl := by
      refine ⟨hcompl0, ?_, ?_⟩
      · have hnc : AMSpaceElem.le (AMSpaceElem.neg c) AMSpaceElem.zero := by
          have := (amSpaceBL X φ).neg_le_neg hc.1; rwa [(amSpaceBL X φ).neg_zero] at this
        have := (amSpaceBL X φ).add_le_add_left hnc AMSpaceElem.unit
        rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this
      · have heq : (amSpaceBL X φ).add AMSpaceElem.unit ((amSpaceBL X φ).neg compl) = c := by
          apply AMSpaceElem.ext; intro x
          change φ.toFun x + -(φ.toFun x + -c.toFun x) = c.toFun x
          rw [Real.neg_add, Real.neg_neg, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
        rw [heq]
        have hcomm : (amSpaceBL X φ).inf compl c = (amSpaceBL X φ).inf c compl :=
          (amSpaceBL X φ).le_antisymm
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
            ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
        rw [hcomm]; exact hc.2.2
    have h1 : bandProj c hc.1 (bandProj (AMSpaceElem.add c r) hcr_comp.1 n) = bandProj c hc.1 n := by
      rw [← bandProj_comp_comp hc hcr_comp n]
      have hinf : (amSpaceBL X φ).inf c (AMSpaceElem.add c r) = c :=
        (amSpaceBL X φ).le_antisymm ((amSpaceBL X φ).inf_le_left _ _)
          ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).le_refl _) (by
            have := (amSpaceBL X φ).add_le_add_left hr_comp.1 c; rwa [(amSpaceBL X φ).toRealVecSpace.add_zero] at this))
      exact bandProj_eq_of_unit_eq _ _ _ _
        (by rw [bandProj_comp_eq _ (comp_inf_isComp hc hcr_comp), bandProj_comp_eq c hc, hinf]) n
    have h2 : bandProj compl hcompl0 (bandProj (AMSpaceElem.add c r) hcr_comp.1 n) = bandProj r hr_comp.1 n := by
      rw [← bandProj_comp_comp hcompl_comp hcr_comp n]
      have hr_le_compl : AMSpaceElem.le r compl := by
        have h := (amSpaceBL X φ).add_le_add_right hle (AMSpaceElem.neg c)
        have hl : AMSpaceElem.add (AMSpaceElem.add c r) (AMSpaceElem.neg c) = r := by
          apply AMSpaceElem.ext; intro x
          change (c.toFun x + r.toFun x) + -c.toFun x = r.toFun x
          rw [Real.add_comm (c.toFun x), Real.add_assoc, Real.add_right_neg, Real.add_zero]
        exact hl ▸ h
      have hinf : (amSpaceBL X φ).inf compl (AMSpaceElem.add c r) = r := by
        apply (amSpaceBL X φ).le_antisymm
        · have hdisj : (amSpaceBL X φ).inf compl c = AMSpaceElem.zero := by
            have hcomm : (amSpaceBL X φ).inf compl c = (amSpaceBL X φ).inf c compl :=
              (amSpaceBL X φ).le_antisymm
                ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
                ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
            rw [hcomm]; exact hc.2.2
          have hcomm : (amSpaceBL X φ).inf compl (AMSpaceElem.add c r) = (amSpaceBL X φ).inf (AMSpaceElem.add c r) compl :=
            (amSpaceBL X φ).le_antisymm
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
              ((amSpaceBL X φ).le_inf ((amSpaceBL X φ).inf_le_right _ _) ((amSpaceBL X φ).inf_le_left _ _))
          rw [hcomm]
          have hstep := (amSpaceBL X φ).inf_add_le hc.1 hr_comp.1 hcompl0
          rw [hc.2.2, (amSpaceBL X φ).zero_add] at hstep
          exact (amSpaceBL X φ).le_trans hstep ((amSpaceBL X φ).inf_le_left r compl)
        · exact (amSpaceBL X φ).le_inf hr_le_compl (by
            have := (amSpaceBL X φ).add_le_add_right hc.1 r; rwa [(amSpaceBL X φ).zero_add] at this)
      exact bandProj_eq_of_unit_eq _ _ _ _
        (by rw [bandProj_comp_eq _ (comp_inf_isComp hcompl_comp hcr_comp), bandProj_comp_eq r hr_comp, hinf]) n
    rw [h1, h2]

-- Algebraic bilinear forms and algebraic tensor product Y ⊗ M
structure BilinForm (Y : BanachLattice.{v}) (M : BanachLattice.{u}) where
  val : Y.carrier → M.carrier → Real
  add_left : ∀ y1 y2 m, val (Y.add y1 y2) m = val y1 m + val y2 m
  smul_left : ∀ a y m, val (Y.smul a y) m = a * val y m
  add_right : ∀ y m1 m2, val y (M.add m1 m2) = val y m1 + val y m2
  smul_right : ∀ a y m, val y (M.smul a m) = a * val y m

def evalList {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    (B : BilinForm Y M) (l : List (Y.carrier × M.carrier)) : Real :=
  l.foldr (fun p acc => B.val p.1 p.2 + acc) 0

theorem evalList_append {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    (B : BilinForm Y M) (l1 l2 : List (Y.carrier × M.carrier)) :
    evalList B (l1 ++ l2) = evalList B l1 + evalList B l2 := by
  induction l1 with
  | nil => exact (Real.zero_add _).symm
  | cons p rest ih =>
    change B.val p.1 p.2 + evalList B (rest ++ l2) = (B.val p.1 p.2 + evalList B rest) + evalList B l2
    rw [ih, Real.add_assoc]

theorem evalList_smul {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    (B : BilinForm Y M) (a : Real) (l : List (Y.carrier × M.carrier)) :
    evalList B (l.map (fun p => (Y.smul a p.1, p.2))) = a * evalList B l := by
  induction l with
  | nil => exact (Real.mul_zero a).symm
  | cons p rest ih =>
    change B.val (Y.smul a p.1) p.2 + evalList B (rest.map (fun p => (Y.smul a p.1, p.2))) =
      a * (B.val p.1 p.2 + evalList B rest)
    rw [B.smul_left, ih, Real.left_distrib]

theorem evalList_neg {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    (B : BilinForm Y M) (l : List (Y.carrier × M.carrier)) :
    evalList B (l.map (fun p => (Y.neg p.1, p.2))) = -evalList B l := by
  have heq : l.map (fun p => (Y.neg p.1, p.2)) = l.map (fun p => (Y.smul (-1) p.1, p.2)) := by
    induction l with
    | nil => rfl
    | cons p rest _ =>
      simp only [List.map_cons, Y.toRealVecSpace.neg_eq_neg_one_smul]
  rw [heq, evalList_smul, Real.neg_mul, Real.one_mul]

def tensorRel (Y : BanachLattice.{v}) (M : BanachLattice.{u})
    (l1 l2 : List (Y.carrier × M.carrier)) : Prop :=
  ∀ B : BilinForm Y M, evalList B l1 = evalList B l2

def tensorSetoid (Y : BanachLattice.{v}) (M : BanachLattice.{u}) :
    Setoid (List (Y.carrier × M.carrier)) where
  r := tensorRel Y M
  iseqv := ⟨fun _ _ => rfl, fun h B => (h B).symm, fun h1 h2 B => (h1 B).trans (h2 B)⟩

abbrev AlgTensor (Y : BanachLattice.{v}) (M : BanachLattice.{u}) : Type (max u v) :=
  Quotient (tensorSetoid Y M)

def pureTensor {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    (y : Y.carrier) (m : M.carrier) : AlgTensor Y M :=
  Quotient.mk (tensorSetoid Y M) [(y, m)]

abbrev algTensorVS (Y : BanachLattice.{v}) (M : BanachLattice.{u}) : RealVecSpace.{max u v} where
  carrier := AlgTensor Y M
  zero := Quotient.mk (tensorSetoid Y M) []
  add := Quotient.lift₂ (fun l1 l2 => Quotient.mk (tensorSetoid Y M) (l1 ++ l2))
    (fun _ _ _ _ h1 h2 => Quotient.sound fun B => by rw [evalList_append, evalList_append, h1 B, h2 B])
  neg := Quotient.lift (fun l => Quotient.mk (tensorSetoid Y M) (l.map (fun p => (Y.neg p.1, p.2))))
    (fun _ _ h => Quotient.sound fun B => by rw [evalList_neg, evalList_neg, h B])
  smul a := Quotient.lift (fun l => Quotient.mk (tensorSetoid Y M) (l.map (fun p => (Y.smul a p.1, p.2))))
    (fun _ _ h => Quotient.sound fun B => by rw [evalList_smul, evalList_smul, h B])
  add_comm := Quotient.ind₂ fun l1 l2 => Quotient.sound fun B => by
    rw [evalList_append, evalList_append, Real.add_comm]
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun l1 l2 l3 => Quotient.sound fun B => by
    rw [evalList_append, evalList_append, evalList_append, evalList_append, Real.add_assoc]
  zero_add := Quotient.ind fun l => Quotient.sound fun B => by
    rw [evalList_append]; exact Real.zero_add _
  add_left_neg := Quotient.ind fun l => Quotient.sound fun B => by
    rw [evalList_append, evalList_neg, Real.add_left_neg]; rfl
  one_smul := Quotient.ind fun l => Quotient.sound fun B => by
    rw [evalList_smul, Real.one_mul]
  mul_smul a b := Quotient.ind fun l => Quotient.sound fun B => by
    rw [evalList_smul, evalList_smul, evalList_smul, Real.mul_assoc]
  smul_add a x y := by
    refine Quotient.inductionOn x fun l1 => ?_
    refine Quotient.inductionOn y fun l2 => ?_
    exact Quotient.sound fun B => by
      change evalList B ((l1 ++ l2).map (fun p => (Y.smul a p.1, p.2))) =
        evalList B (l1.map (fun p => (Y.smul a p.1, p.2)) ++ l2.map (fun p => (Y.smul a p.1, p.2)))
      rw [evalList_smul, evalList_append, evalList_append, evalList_smul, evalList_smul, Real.left_distrib]
  add_smul a b := Quotient.ind fun l => Quotient.sound fun B => by
    rw [evalList_smul, evalList_append, evalList_smul, evalList_smul, Real.right_distrib]

-- Evaluation of a list in Y via a linear functional ω on M_φ
def sumY {Y : BanachLattice.{v}} (ys : List Y.carrier) : Y.carrier :=
  ys.foldr Y.add Y.zero

theorem sumY_append {Y : BanachLattice.{v}} (l1 l2 : List Y.carrier) :
    sumY (l1 ++ l2) = Y.add (sumY l1) (sumY l2) := by
  induction l1 with
  | nil => exact (Y.zero_add _).symm
  | cons y rest ih =>
    change Y.add y (sumY (rest ++ l2)) = Y.add (Y.add y (sumY rest)) (sumY l2)
    rw [ih, Y.add_assoc]

theorem sumY_nonneg {Y : BanachLattice.{v}} (ys : List Y.carrier)
    (h : ∀ y, y ∈ ys → Y.le Y.zero y) : Y.le Y.zero (sumY ys) := by
  induction ys with
  | nil => exact Y.le_refl _
  | cons y rest ih =>
    have hy := h y (List.Mem.head rest)
    have hr := ih (fun z hz => h z (List.Mem.tail y hz))
    have := Y.add_le_add hy hr; rwa [Y.zero_add] at this

-- If l1 ~ l2 in Y ⊗ M and ω : M → ℝ is linear, then ∑ ω(m_i) y_i agrees in Y!
theorem tensorRel_contract_right {Y : BanachLattice.{v}} {M : BanachLattice.{u}}
    {l1 l2 : List (Y.carrier × M.carrier)} (hrel : tensorRel Y M l1 l2)
    (ω : M.carrier → Real)
    (hω_add : ∀ m1 m2, ω (M.add m1 m2) = ω m1 + ω m2)
    (hω_smul : ∀ a m, ω (M.smul a m) = a * ω m) :
    sumY (l1.map (fun p => Y.smul (ω p.2) p.1)) = sumY (l2.map (fun p => Y.smul (ω p.2) p.1)) := by
  let u1 := sumY (l1.map (fun p => Y.smul (ω p.2) p.1))
  let u2 := sumY (l2.map (fun p => Y.smul (ω p.2) p.1))
  let w := Y.add u1 (Y.neg u2)
  -- By exists_posNormFunc_eq_norm, find a linear functional ψ on Y with ψ(w) = ‖w‖ (or use Hahn-Banach on Y.norm)
  have hw0 : Y.norm w = 0 := by
    let pY : Sublinear Y.toRealVecSpace := {
      toFun := Y.norm
      add_le := Y.norm_add_le
      pos_smul := fun a y ha => by rw [Y.norm_smul, Real.abs_of_nonneg ha]
    }
    let WY : Subspace Y.toRealVecSpace := {
      mem := fun y => ∃ t : Real, y = Y.smul t w
      zero_mem := ⟨0, (Y.toRealVecSpace.zero_smul w).symm⟩
      add_mem := fun ⟨t1, h1⟩ ⟨t2, h2⟩ => ⟨t1 + t2, by rw [h1, h2, Y.add_smul]⟩
      smul_mem := fun a _ ⟨t, h⟩ => ⟨a * t, by rw [h, Y.mul_smul]⟩
    }
    by_cases hwn : Y.norm w = 0
    · exact hwn
    · exfalso
      have huniq : ∀ t1 t2 : Real, Y.smul t1 w = Y.smul t2 w → t1 = t2 := by
        intro t1 t2 heq
        have hdiff : Y.smul (t1 - t2) w = Y.zero := by
          change Y.smul (t1 + -t2) w = Y.zero
          rw [Y.add_smul, heq, ← Y.add_smul, Real.add_right_neg, Y.toRealVecSpace.zero_smul]
        have hnorm := Y.norm_smul (t1 - t2) w
        rw [hdiff, Y.norm_zero] at hnorm
        have habs0 : Real.abs (t1 - t2) = 0 := by
          by_cases h : Real.abs (t1 - t2) = 0
          · exact h
          · exfalso
            have := Real.mul_pos ⟨Real.abs_nonneg _, Ne.symm h⟩ ⟨Y.norm_nonneg w, Ne.symm hwn⟩
            exact this.2 hnorm
        have h0 := Real.abs_eq_zero'.mp habs0
        have h1 := congrArg (· + t2) h0
        change (t1 + -t2) + t2 = 0 + t2 at h1
        rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at h1
      let f0 : Y.carrier → Real := fun y =>
        if h : WY.mem y then Classical.choose h * Y.norm w else 0
      have hf0 : ∀ t : Real, f0 (Y.smul t w) = t * Y.norm w := by
        intro t; have hmem : WY.mem (Y.smul t w) := ⟨t, rfl⟩
        dsimp only [f0]; rw [dite_eq_left hmem, huniq _ t (Classical.choose_spec hmem).symm]
      rcases hahn_banach pY WY f0
        (fun {y1 y2} ⟨t1, h1⟩ ⟨t2, h2⟩ => by rw [h1, h2, ← Y.add_smul, hf0, hf0, hf0, Real.right_distrib])
        (fun a {y} ⟨t, h⟩ => by rw [h, ← Y.mul_smul, hf0, hf0, Real.mul_assoc])
        (fun {y} ⟨t, h⟩ => by
          rw [h, hf0]; change t * Y.norm w ≤ Y.norm (Y.smul t w)
          rw [Y.norm_smul]; exact Real.mul_le_mul_of_nonneg_right (Real.le_abs_self t) (Y.norm_nonneg w))
        with ⟨ψ, hψ_add, hψ_smul, _, hψ_ext⟩
      let B : BilinForm Y M := {
        val := fun y m => ψ y * ω m
        add_left := fun y1 y2 m => by rw [hψ_add, Real.right_distrib]
        smul_left := fun a y m => by rw [hψ_smul, Real.mul_assoc]
        add_right := fun y m1 m2 => by rw [hω_add, Real.left_distrib]
        smul_right := fun a y m => by rw [hω_smul, ← Real.mul_assoc, Real.mul_comm (ψ y) a, Real.mul_assoc]
      }
      have heval : ∀ l : List (Y.carrier × M.carrier),
          evalList B l = ψ (sumY (l.map (fun p => Y.smul (ω p.2) p.1))) := by
        intro l; induction l with
        | nil =>
          change 0 = ψ Y.zero
          have h0 := hψ_smul 0 Y.zero; rw [Y.toRealVecSpace.zero_smul, Real.zero_mul] at h0; exact h0.symm
        | cons p rest ih =>
          change ψ p.1 * ω p.2 + evalList B rest = ψ (Y.add (Y.smul (ω p.2) p.1) (sumY (rest.map _)))
          rw [hψ_add, hψ_smul, Real.mul_comm (ω p.2) (ψ p.1), ih]
      have hψeq : ψ u1 = ψ u2 := by rw [← heval l1, ← heval l2, hrel B]
      have hψw0 : ψ w = 0 := by
        dsimp only [w]
        rw [hψ_add, Y.toRealVecSpace.neg_eq_neg_one_smul, hψ_smul, Real.neg_mul, Real.one_mul, hψeq, Real.add_right_neg]
      have hψwn : ψ w = Y.norm w := by
        have h1 := hψ_ext w ⟨1, (Y.one_smul w).symm⟩
        have h2 : f0 w = Y.norm w := by have := hf0 1; rwa [Y.one_smul, Real.one_mul] at this
        exact h1.trans h2
      exact hwn (hψwn.symm.trans hψw0)
  have hwz : w = Y.zero := Y.norm_eq_zero hw0
  have h := congrArg (fun z => Y.add z u2) hwz
  dsimp only [w] at h
  rwa [Y.add_assoc, Y.add_left_neg, Y.toRealVecSpace.add_zero, Y.zero_add] at h

-- Positive cone in Y ⊗ M_φ
def inPosCone {Y : BanachLattice.{v}} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (t : AlgTensor Y (amSpaceBL X φ)) : Prop :=
  ∃ ps : List (Y.carrier × AMSpaceElem X φ),
    (∀ p, p ∈ ps → Y.le Y.zero p.1 ∧ AMSpaceElem.le AMSpaceElem.zero p.2) ∧
    t = Quotient.mk (tensorSetoid Y (amSpaceBL X φ)) ps

-- Every element t ∈ Y ⊗ M_φ is dominated by y ⊗ e for some y ≥ 0
theorem exists_dom_inPosCone {Y : BanachLattice.{v}} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (t : AlgTensor Y (amSpaceBL X φ)) :
    ∃ y : Y.carrier, Y.le Y.zero y ∧
      inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg t)) := by
  refine Quotient.inductionOn t fun l => ?_
  induction l with
  | nil =>
    refine ⟨Y.zero, Y.le_refl _, [], (fun q hq => by cases hq), ?_⟩
    exact Quotient.sound fun B => by
      rw [evalList_append]
      change (B.val Y.zero AMSpaceElem.unit + 0) + 0 = 0
      have h0 : B.val Y.zero AMSpaceElem.unit = 0 := by
        have := B.smul_left 0 Y.zero AMSpaceElem.unit
        rw [Y.toRealVecSpace.zero_smul, Real.zero_mul] at this; exact this
      rw [h0, Real.add_zero, Real.add_zero]
  | cons p rest ih =>
    rcases ih with ⟨y_rest, hy_rest, ps_rest, hps_rest, heq_rest⟩
    let y_p := Y.smul p.2.amNorm (Y.abs p.1)
    have hy_p : Y.le Y.zero y_p := Y.smul_nonneg (AMSpaceElem.amNorm_nonneg p.2) (Y.abs_nonneg p.1)
    let m1 := AMSpaceElem.add (AMSpaceElem.smul p.2.amNorm AMSpaceElem.unit) (AMSpaceElem.neg p.2)
    let m2 := AMSpaceElem.add (AMSpaceElem.smul p.2.amNorm AMSpaceElem.unit) p.2
    have hm1 : AMSpaceElem.le AMSpaceElem.zero m1 := by
      have h := le_amNorm_smul_unit' p.2
      have := (amSpaceBL X φ).add_le_add_right h (AMSpaceElem.neg p.2)
      rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
    have hm2 : AMSpaceElem.le AMSpaceElem.zero m2 := by
      have h := le_amNorm_smul_unit' (AMSpaceElem.neg p.2)
      have hnorm : (AMSpaceElem.neg p.2).amNorm = p.2.amNorm := by
        have := (amSpaceBL X φ).norm_smul (-1) p.2
        rw [← (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
            Real.abs_of_nonneg Real.zero_le_one', Real.one_mul] at this
        exact this
      rw [hnorm] at h
      have := (amSpaceBL X φ).add_le_add_right h p.2
      rwa [(amSpaceBL X φ).add_left_neg] at this
    let ps_p : List (Y.carrier × AMSpaceElem X φ) := [(Y.posPart p.1, m1), (Y.negPart p.1, m2)]
    refine ⟨Y.add y_p y_rest, by have := Y.add_le_add hy_p hy_rest; rwa [Y.zero_add] at this,
      ps_p ++ ps_rest, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · dsimp only [ps_p] at h1
        cases h1 with
        | head => exact ⟨Y.le_sup_right _ _, hm1⟩
        | tail _ h1' =>
          cases h1' with
          | head => exact ⟨Y.le_sup_right _ _, hm2⟩
          | tail _ h1'' => cases h1''
      · exact hps_rest q h2
    · apply Quotient.sound; intro B
      have hrest_B : evalList B ([(y_rest, AMSpaceElem.unit)] ++ rest.map (fun q => (Y.neg q.1, q.2))) =
          evalList B ps_rest := Quotient.exact heq_rest B
      rw [evalList_append, evalList_append]
      change (B.val (Y.add y_p y_rest) AMSpaceElem.unit + 0) +
        (B.val (Y.neg p.1) p.2 + evalList B (rest.map (fun q => (Y.neg q.1, q.2)))) =
        (B.val (Y.posPart p.1) m1 + (B.val (Y.negPart p.1) m2 + 0)) + evalList B ps_rest
      rw [Real.add_zero, Real.add_zero, B.add_left]
      have hrest_B' : B.val y_rest AMSpaceElem.unit + evalList B (rest.map (fun q => (Y.neg q.1, q.2))) =
          evalList B ps_rest := by
        rw [evalList_append] at hrest_B
        change (B.val y_rest AMSpaceElem.unit + 0) + _ = _ at hrest_B
        rwa [Real.add_zero] at hrest_B
      have hp_B : B.val y_p AMSpaceElem.unit + B.val (Y.neg p.1) p.2 =
          B.val (Y.posPart p.1) m1 + B.val (Y.negPart p.1) m2 := by
        dsimp only [y_p, m1, m2]
        rw [B.smul_left, ← Y.posPart_add_negPart p.1, B.add_left, Real.left_distrib]
        rw [B.add_right, B.smul_right, B.add_right, B.smul_right]
        have hneg_m : B.val (Y.posPart p.1) (AMSpaceElem.neg p.2) = -B.val (Y.posPart p.1) p.2 := by
          have h1 : AMSpaceElem.neg p.2 = AMSpaceElem.smul (-1) p.2 :=
            (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul p.2
          rw [h1, B.smul_right, Real.neg_mul, Real.one_mul]
        have hneg_y : B.val (Y.neg p.1) p.2 = -B.val (Y.posPart p.1) p.2 + B.val (Y.negPart p.1) p.2 := by
          have h1 := congrArg (fun z => B.val z p.2) (Y.posPart_sub_negPart p.1)
          rw [B.add_left] at h1
          have hny : B.val (Y.neg p.1) p.2 = -B.val p.1 p.2 := by
            rw [Y.toRealVecSpace.neg_eq_neg_one_smul, B.smul_left, Real.neg_mul, Real.one_mul]
          have hnn : B.val (Y.neg (Y.negPart p.1)) p.2 = -B.val (Y.negPart p.1) p.2 := by
            rw [Y.toRealVecSpace.neg_eq_neg_one_smul, B.smul_left, Real.neg_mul, Real.one_mul]
          rw [hny, ← h1, hnn, Real.neg_add, Real.neg_neg]
        rw [hneg_m, hneg_y]
        let a := p.2.amNorm * B.val (Y.posPart p.1) AMSpaceElem.unit
        let b := p.2.amNorm * B.val (Y.negPart p.1) AMSpaceElem.unit
        let c := -B.val (Y.posPart p.1) p.2
        let d := B.val (Y.negPart p.1) p.2
        calc (a + b) + (c + d) = a + (b + (c + d)) := Real.add_assoc _ _ _
          _ = a + (c + (b + d)) := by congr 1; rw [← Real.add_assoc b, Real.add_comm b c, Real.add_assoc c]
          _ = (a + c) + (b + d) := (Real.add_assoc _ _ _).symm
      rw [← hrest_B', ← hp_B]
      let a := B.val y_p AMSpaceElem.unit
      let b := B.val y_rest AMSpaceElem.unit
      let c := B.val (Y.neg p.1) p.2
      let d := evalList B (rest.map (fun q => (Y.neg q.1, q.2)))
      calc (a + b) + (c + d) = a + (b + (c + d)) := Real.add_assoc _ _ _
        _ = a + (c + (b + d)) := by congr 1; rw [← Real.add_assoc b, Real.add_comm b c, Real.add_assoc c]
        _ = (a + c) + (b + d) := (Real.add_assoc _ _ _).symm

noncomputable def tensorSublinear (Y : BanachLattice.{v}) (X : BanachLattice.{u}) (φ : PosNormFunc X) :
    Sublinear (algTensorVS Y (amSpaceBL X φ)) where
  toFun t := Real.sInf (fun r : Real => ∃ y : Y.carrier, Y.le Y.zero y ∧
      inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg t)) ∧ r = Y.norm y)
    (let ⟨y, hy, hc⟩ := exists_dom_inPosCone t; ⟨Y.norm y, y, hy, hc, rfl⟩)
    ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩
  add_le t1 t2 := by
    apply Real.le_of_forall_pos_le_add; intro eps heps
    let half := eps * Real.inv 2
    have hhalf : 0 < half := Real.mul_pos heps (Real.inv_pos Real.zero_lt_two')
    let S1 : Real → Prop := fun r => ∃ y, Y.le Y.zero y ∧
      inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg t1)) ∧ r = Y.norm y
    let S2 : Real → Prop := fun r => ∃ y, Y.le Y.zero y ∧
      inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg t2)) ∧ r = Y.norm y
    let hne1 : ∃ r, S1 r := let ⟨y, hy, hc⟩ := exists_dom_inPosCone t1; ⟨Y.norm y, y, hy, hc, rfl⟩
    let hbdd1 : ∃ b, ∀ r, S1 r → b ≤ r := ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩
    let hne2 : ∃ r, S2 r := let ⟨y, hy, hc⟩ := exists_dom_inPosCone t2; ⟨Y.norm y, y, hy, hc, rfl⟩
    let hbdd2 : ∃ b, ∀ r, S2 r → b ≤ r := ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩
    have hex1 : ∃ y1 : Y.carrier, Y.le Y.zero y1 ∧
        inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y1 AMSpaceElem.unit)
          ((algTensorVS Y (amSpaceBL X φ)).neg t1)) ∧
        Y.norm y1 ≤ Real.sInf S1 hne1 hbdd1 + half :=
      Classical.byContradiction fun hnone => by
        have hlb : Real.sInf S1 hne1 hbdd1 + half ≤ Real.sInf S1 hne1 hbdd1 :=
          Real.le_sInf fun r ⟨y, hy, hc, hr⟩ =>
            ((Real.lt_or_ge (Real.sInf S1 hne1 hbdd1 + half) r).resolve_right fun hle => hnone ⟨y, hy, hc, hr ▸ hle⟩).1
        have hlt : Real.sInf S1 hne1 hbdd1 < Real.sInf S1 hne1 hbdd1 + half := by
          have := Real.add_lt_add_left hhalf (Real.sInf S1 hne1 hbdd1); rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hlb hlt
    have hex2 : ∃ y2 : Y.carrier, Y.le Y.zero y2 ∧
        inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y2 AMSpaceElem.unit)
          ((algTensorVS Y (amSpaceBL X φ)).neg t2)) ∧
        Y.norm y2 ≤ Real.sInf S2 hne2 hbdd2 + half :=
      Classical.byContradiction fun hnone => by
        have hlb : Real.sInf S2 hne2 hbdd2 + half ≤ Real.sInf S2 hne2 hbdd2 :=
          Real.le_sInf fun r ⟨y, hy, hc, hr⟩ =>
            ((Real.lt_or_ge (Real.sInf S2 hne2 hbdd2 + half) r).resolve_right fun hle => hnone ⟨y, hy, hc, hr ▸ hle⟩).1
        have hlt : Real.sInf S2 hne2 hbdd2 < Real.sInf S2 hne2 hbdd2 + half := by
          have := Real.add_lt_add_left hhalf (Real.sInf S2 hne2 hbdd2); rwa [Real.add_zero] at this
        exact Real.not_lt_of_ge hlb hlt
    rcases hex1 with ⟨y1, hy1, ⟨ps1, hps1, heq1⟩, hn1⟩
    rcases hex2 with ⟨y2, hy2, ⟨ps2, hps2, heq2⟩, hn2⟩
    have hc12 : inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.add y1 y2) AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).add t1 t2))) := by
      refine ⟨ps1 ++ ps2, fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hps1 q h1
        · exact hps2 q h2, ?_⟩
      have hadd_pure : pureTensor (Y.add y1 y2) AMSpaceElem.unit =
          (algTensorVS Y (amSpaceBL X φ)).add (pureTensor y1 AMSpaceElem.unit) (pureTensor y2 AMSpaceElem.unit) :=
        Quotient.sound fun B => by
          rw [evalList_append]
          change B.val (Y.add y1 y2) AMSpaceElem.unit + 0 =
            (B.val y1 AMSpaceElem.unit + 0) + (B.val y2 AMSpaceElem.unit + 0)
          rw [B.add_left, Real.add_zero, Real.add_zero, Real.add_zero]
      have hneg_add : (algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).add t1 t2) =
          (algTensorVS Y (amSpaceBL X φ)).add ((algTensorVS Y (amSpaceBL X φ)).neg t1)
            ((algTensorVS Y (amSpaceBL X φ)).neg t2) := by
        rw [(algTensorVS Y (amSpaceBL X φ)).neg_eq_neg_one_smul,
            (algTensorVS Y (amSpaceBL X φ)).smul_add,
            ← (algTensorVS Y (amSpaceBL X φ)).neg_eq_neg_one_smul,
            ← (algTensorVS Y (amSpaceBL X φ)).neg_eq_neg_one_smul]
      have h12 : (algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.add y1 y2) AMSpaceElem.unit)
          ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).add t1 t2)) =
          (algTensorVS Y (amSpaceBL X φ)).add
            ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y1 AMSpaceElem.unit) ((algTensorVS Y (amSpaceBL X φ)).neg t1))
            ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y2 AMSpaceElem.unit) ((algTensorVS Y (amSpaceBL X φ)).neg t2)) := by
        rw [hadd_pure, hneg_add]
        let V := algTensorVS Y (amSpaceBL X φ)
        let a : V.carrier := pureTensor (M := amSpaceBL X φ) y1 AMSpaceElem.unit
        let b : V.carrier := pureTensor (M := amSpaceBL X φ) y2 AMSpaceElem.unit
        let c : V.carrier := V.neg t1
        let d : V.carrier := V.neg t2
        change V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d)
        calc V.add (V.add a b) (V.add c d)
            = V.add a (V.add b (V.add c d)) := V.add_assoc _ _ _
          _ = V.add a (V.add c (V.add b d)) := by
              congr 1; rw [← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d]
          _ = V.add (V.add a c) (V.add b d) := (V.add_assoc _ _ _).symm
      rw [h12, heq1, heq2]; rfl
    have hy12 : Y.le Y.zero (Y.add y1 y2) := by have := Y.add_le_add hy1 hy2; rwa [Y.zero_add] at this
    have hinf := Real.sInf_le (S := fun r => ∃ y, Y.le Y.zero y ∧
      inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
        ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).add t1 t2))) ∧ r = Y.norm y)
      (hne := let ⟨y, hy, hc⟩ := exists_dom_inPosCone ((algTensorVS Y (amSpaceBL X φ)).add t1 t2); ⟨Y.norm y, y, hy, hc, rfl⟩)
      (hbdd := ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩)
      ⟨Y.add y1 y2, hy12, hc12, rfl⟩
    have h2h : half + half = eps := by
      dsimp only [half]
      rw [← Real.left_distrib, ← Real.one_mul (Real.inv 2), ← Real.right_distrib,
          ← Real.two_eq_one_add_one', Real.mul_inv_cancel (Ne.symm Real.zero_lt_two'.2), Real.mul_one]
    calc Real.sInf _ _ _ ≤ Y.norm (Y.add y1 y2) := hinf
      _ ≤ Y.norm y1 + Y.norm y2 := Y.norm_add_le y1 y2
      _ ≤ (Real.sInf S1 hne1 hbdd1 + half) + (Real.sInf S2 hne2 hbdd2 + half) := Real.add_le_add hn1 hn2
      _ = (Real.sInf S1 hne1 hbdd1 + Real.sInf S2 hne2 hbdd2) + eps := by
          rw [← h2h]
          let a := Real.sInf S1 hne1 hbdd1
          let b := Real.sInf S2 hne2 hbdd2
          calc (a + half) + (b + half) = a + (half + (b + half)) := Real.add_assoc _ _ _
            _ = a + (b + (half + half)) := by congr 1; rw [← Real.add_assoc half, Real.add_comm half b, Real.add_assoc b]
            _ = (a + b) + (half + half) := (Real.add_assoc _ _ _).symm
  pos_smul a t ha := by
    by_cases ha0 : a = 0
    · subst ha0
      rw [Real.zero_mul, (algTensorVS Y (amSpaceBL X φ)).zero_smul]
      apply Real.le_antisymm
      · have h0 : inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor Y.zero AMSpaceElem.unit)
            ((algTensorVS Y (amSpaceBL X φ)).neg (algTensorVS Y (amSpaceBL X φ)).zero)) := by
          refine ⟨[], (fun q hq => by cases hq), ?_⟩
          exact Quotient.sound fun B => by
            rw [evalList_append]
            change (B.val Y.zero AMSpaceElem.unit + 0) + 0 = 0
            have h0 : B.val Y.zero AMSpaceElem.unit = 0 := by
              have := B.smul_left 0 Y.zero AMSpaceElem.unit
              rw [Y.toRealVecSpace.zero_smul, Real.zero_mul] at this; exact this
            rw [h0, Real.add_zero, Real.add_zero]
        have : Real.sInf (fun r => ∃ y, Y.le Y.zero y ∧
            inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
              ((algTensorVS Y (amSpaceBL X φ)).neg (algTensorVS Y (amSpaceBL X φ)).zero)) ∧ r = Y.norm y)
            (let ⟨y, hy, hc⟩ := exists_dom_inPosCone (algTensorVS Y (amSpaceBL X φ)).zero; ⟨Y.norm y, y, hy, hc, rfl⟩)
            ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩ ≤ Y.norm Y.zero :=
          Real.sInf_le ⟨Y.zero, Y.le_refl _, h0, rfl⟩
        rwa [Y.norm_zero] at this
      · exact Real.le_sInf fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y
    · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
      have hscale : ∀ (c : Real) (_ : 0 ≤ c) (u : AlgTensor Y (amSpaceBL X φ)),
          inPosCone u → inPosCone ((algTensorVS Y (amSpaceBL X φ)).smul c u) := by
        intro c hc u ⟨ps, hps, heq⟩
        refine ⟨ps.map (fun p => (Y.smul c p.1, p.2)), fun q hq => ?_, by rw [heq]; rfl⟩
        clear heq u
        induction ps with
        | nil => cases hq
        | cons p rest ih =>
          cases hq with
          | head => exact ⟨Y.smul_nonneg hc (hps p (List.Mem.head rest)).1, (hps p (List.Mem.head rest)).2⟩
          | tail _ htl => exact ih (fun r hr => hps r (List.Mem.tail p hr)) htl
      have hpure_smul : ∀ (c : Real) (y : Y.carrier),
          pureTensor (Y.smul c y) AMSpaceElem.unit =
          (algTensorVS Y (amSpaceBL X φ)).smul c (pureTensor y AMSpaceElem.unit) :=
        fun _ _ => rfl
      let St : Real → Prop := fun r => ∃ y, Y.le Y.zero y ∧
        inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
          ((algTensorVS Y (amSpaceBL X φ)).neg t)) ∧ r = Y.norm y
      let Sat : Real → Prop := fun r => ∃ y, Y.le Y.zero y ∧
        inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
          ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).smul a t))) ∧ r = Y.norm y
      let hnet : ∃ r, St r := let ⟨y, hy, hc⟩ := exists_dom_inPosCone t; ⟨Y.norm y, y, hy, hc, rfl⟩
      let hbddt : ∃ b, ∀ r, St r → b ≤ r := ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩
      let hneat : ∃ r, Sat r :=
        let ⟨y, hy, hc⟩ := exists_dom_inPosCone ((algTensorVS Y (amSpaceBL X φ)).smul a t); ⟨Y.norm y, y, hy, hc, rfl⟩
      let hbddat : ∃ b, ∀ r, Sat r → b ≤ r := ⟨0, fun _ ⟨y, _, _, hr⟩ => hr ▸ Y.norm_nonneg y⟩
      apply Real.le_antisymm
      · have hle : Real.inv a * Real.sInf Sat hneat hbddat ≤ Real.sInf St hnet hbddt := by
          apply Real.le_sInf; rintro r ⟨y, hy, hc, hr⟩
          have hc' : inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.smul a y) AMSpaceElem.unit)
              ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).smul a t))) := by
            have heq : (algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.smul a y) AMSpaceElem.unit)
                ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).smul a t)) =
                (algTensorVS Y (amSpaceBL X φ)).smul a ((algTensorVS Y (amSpaceBL X φ)).add
                  (pureTensor y AMSpaceElem.unit) ((algTensorVS Y (amSpaceBL X φ)).neg t)) := by
              rw [hpure_smul, (algTensorVS Y (amSpaceBL X φ)).smul_add, (algTensorVS Y (amSpaceBL X φ)).smul_neg]
            rw [heq]; exact hscale a ha _ hc
          have hinf : Real.sInf Sat hneat hbddat ≤ Y.norm (Y.smul a y) :=
            Real.sInf_le ⟨Y.smul a y, Y.smul_nonneg ha hy, hc', rfl⟩
          rw [Y.norm_smul, Real.abs_of_nonneg ha] at hinf
          have h2 := Real.mul_le_mul_of_nonneg_left hinf (Real.inv_pos hap).1
          have h2' : Real.inv a * Real.sInf Sat hneat hbddat ≤ (Real.inv a * a) * Y.norm y := by
            rw [Real.mul_assoc]; exact h2
          have hinv : Real.inv a * a = 1 := by rw [Real.mul_comm, Real.mul_inv_cancel ha0]
          rw [hinv, Real.one_mul, ← hr] at h2'
          exact h2'
        have h3 := Real.mul_le_mul_of_nonneg_left hle ha
        rwa [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul] at h3
      · have hle : a * Real.sInf St hnet hbddt ≤ Real.sInf Sat hneat hbddat := by
          apply Real.le_sInf; rintro r ⟨y, hy, hc, hr⟩
          have hc' : inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.smul (Real.inv a) y) AMSpaceElem.unit)
              ((algTensorVS Y (amSpaceBL X φ)).neg t)) := by
            have heq : (algTensorVS Y (amSpaceBL X φ)).add (pureTensor (Y.smul (Real.inv a) y) AMSpaceElem.unit)
                ((algTensorVS Y (amSpaceBL X φ)).neg t) =
                (algTensorVS Y (amSpaceBL X φ)).smul (Real.inv a) ((algTensorVS Y (amSpaceBL X φ)).add
                  (pureTensor y AMSpaceElem.unit) ((algTensorVS Y (amSpaceBL X φ)).neg ((algTensorVS Y (amSpaceBL X φ)).smul a t))) := by
              rw [hpure_smul, (algTensorVS Y (amSpaceBL X φ)).smul_add, (algTensorVS Y (amSpaceBL X φ)).smul_neg,
                  ← (algTensorVS Y (amSpaceBL X φ)).mul_smul, Real.mul_comm (Real.inv a),
                  Real.mul_inv_cancel ha0, (algTensorVS Y (amSpaceBL X φ)).one_smul]
            rw [heq]; exact hscale (Real.inv a) (Real.inv_pos hap).1 _ hc
          have hinf : Real.sInf St hnet hbddt ≤ Y.norm (Y.smul (Real.inv a) y) :=
            Real.sInf_le ⟨Y.smul (Real.inv a) y, Y.smul_nonneg (Real.inv_pos hap).1 hy, hc', rfl⟩
          rw [Y.norm_smul, Real.abs_of_nonneg (Real.inv_pos hap).1] at hinf
          have h2 := Real.mul_le_mul_of_nonneg_left hinf ha
          rw [← Real.mul_assoc, Real.mul_inv_cancel ha0, Real.one_mul, ← hr] at h2
          exact h2
        exact hle

-- Evaluate T0 on a list of pairs in Y0 × M_φ
def evalT0 {Y : BanachLattice.{v}} {Y0 : ClosedSublattice Y} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (T0 : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ))
    (l0 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ)) : Real :=
  l0.foldr (fun p acc => (T0.toFun p.1).val p.2 + acc) 0

theorem evalT0_append {Y : BanachLattice.{v}} {Y0 : ClosedSublattice Y} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (T0 : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ))
    (l1 l2 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ)) :
    evalT0 T0 (l1 ++ l2) = evalT0 T0 l1 + evalT0 T0 l2 := by
  induction l1 with
  | nil => exact (Real.zero_add _).symm
  | cons p rest ih =>
    change (T0.toFun p.1).val p.2 + evalT0 T0 (rest ++ l2) = ((T0.toFun p.1).val p.2 + evalT0 T0 rest) + evalT0 T0 l2
    rw [ih, Real.add_assoc]

theorem evalT0_smul {Y : BanachLattice.{v}} {Y0 : ClosedSublattice Y} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (T0 : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ)) (a : Real)
    (l0 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ)) :
    evalT0 T0 (l0.map (fun p => (Y0.toBanachLattice.smul a p.1, p.2))) = a * evalT0 T0 l0 := by
  induction l0 with
  | nil => exact (Real.mul_zero a).symm
  | cons p rest ih =>
    change (T0.toFun (Y0.toBanachLattice.smul a p.1)).val p.2 + evalT0 T0 (rest.map _) =
      a * ((T0.toFun p.1).val p.2 + evalT0 T0 rest)
    rw [T0.map_smul, ih, Real.left_distrib]; rfl

-- Helper: sum of a list of reals
def sumReal (rs : List Real) : Real := rs.foldr (· + ·) 0

theorem sumReal_map_add {α : Type _} (l : List α) (f g : α → Real) :
    sumReal (l.map (fun a => f a + g a)) = sumReal (l.map f) + sumReal (l.map g) := by
  induction l with
  | nil => exact (Real.add_zero 0).symm
  | cons a rest ih =>
    change (f a + g a) + sumReal (rest.map _) = (f a + sumReal (rest.map f)) + (g a + sumReal (rest.map g))
    rw [ih]
    calc (f a + g a) + (sumReal (rest.map f) + sumReal (rest.map g))
        = f a + (g a + (sumReal (rest.map f) + sumReal (rest.map g))) := Real.add_assoc _ _ _
      _ = f a + (sumReal (rest.map f) + (g a + sumReal (rest.map g))) := by
          congr 1; rw [← Real.add_assoc (g a), Real.add_comm (g a), Real.add_assoc]
      _ = (f a + sumReal (rest.map f)) + (g a + sumReal (rest.map g)) := (Real.add_assoc _ _ _).symm

theorem sumReal_map_le {α : Type _} (l : List α) (f g : α → Real)
    (h : ∀ a, a ∈ l → f a ≤ g a) : sumReal (l.map f) ≤ sumReal (l.map g) := by
  induction l with
  | nil => exact Real.le_refl 0
  | cons a rest ih =>
    exact Real.add_le_add (h a (List.Mem.head rest)) (ih (fun b hb => h b (List.Mem.tail a hb)))

theorem sumReal_map_mul_left {α : Type _} (l : List α) (c : Real) (f : α → Real) :
    sumReal (l.map (fun a => c * f a)) = c * sumReal (l.map f) := by
  induction l with
  | nil => exact (Real.mul_zero c).symm
  | cons a rest ih =>
    change c * f a + sumReal (rest.map _) = c * (f a + sumReal (rest.map f))
    rw [ih, Real.left_distrib]

theorem sumReal_swap {α β : Type _} (l1 : List α) (l2 : List β) (f : α → β → Real) :
    sumReal (l1.map (fun a => sumReal (l2.map (fun b => f a b)))) =
    sumReal (l2.map (fun b => sumReal (l1.map (fun a => f a b)))) := by
  induction l1 with
  | nil =>
    change 0 = sumReal (l2.map (fun _ => 0))
    induction l2 with
    | nil => rfl
    | cons _ rest ih => change 0 = 0 + sumReal (rest.map (fun _ => 0)); rw [← ih, Real.add_zero]
  | cons a rest ih =>
    change sumReal (l2.map (fun b => f a b)) + sumReal (rest.map (fun a' => sumReal (l2.map (fun b => f a' b)))) =
      sumReal (l2.map (fun b => f a b + sumReal (rest.map (fun a' => f a' b))))
    rw [ih, ← sumReal_map_add]

theorem dualAL_val_sumAM {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (f : DualALElem X φ) (cs : List (AMSpaceElem X φ)) :
    f.val (sumAM cs) = sumReal (cs.map f.val) := by
  induction cs with
  | nil => exact f.map_zero
  | cons c rest ih =>
    change f.val (AMSpaceElem.add c (sumAM rest)) = f.val c + sumReal (rest.map f.val)
    rw [f.map_add, ih]

-- Main Freudenthal + tensor inequality: if T0.opNorm ≤ 1 and y ⊗ e - l0 ∈ C, then evalT0 T0 l0 ≤ ‖y‖_Y
theorem evalT0_le_norm {Y : BanachLattice.{v}} {Y0 : ClosedSublattice Y} {X : BanachLattice.{u}} {φ : PosNormFunc X}
    (T0 : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ)) (hT0 : T0.opNorm ≤ 1)
    (l0 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ))
    {y : Y.carrier} (hy0 : Y.le Y.zero y)
    (hc : inPosCone ((algTensorVS Y (amSpaceBL X φ)).add (pureTensor y AMSpaceElem.unit)
      ((algTensorVS Y (amSpaceBL X φ)).neg (Quotient.mk (tensorSetoid Y (amSpaceBL X φ))
        (l0.map (fun p => (p.1.1, p.2))))))) :
    evalT0 T0 l0 ≤ Y.norm y := by
  rcases hc with ⟨ps, hps, hrel_q⟩
  have hrel : tensorRel Y (amSpaceBL X φ)
      ([(y, AMSpaceElem.unit)] ++ (l0.map (fun p => (p.1.1, p.2))).map (fun q => (Y.neg q.1, q.2))) ps :=
    Quotient.exact hrel_q
  -- Let C_l0 = ∑_{(z,n) ∈ l0} ‖z‖ ≥ 0
  let C_l0 : Real := sumReal (l0.map (fun p => Y.norm p.1.1))
  have hC0 : 0 ≤ C_l0 := by
    have h0 : sumReal (l0.map (fun _ => (0 : Real))) = 0 := by
      clear hrel hrel_q ps hps C_l0
      induction l0 with
      | nil => rfl
      | cons _ rest ih => change 0 + sumReal (rest.map (fun _ => (0 : Real))) = 0; rw [ih, Real.add_zero]
    rw [← h0]; exact sumReal_map_le l0 _ _ (fun p _ => Y.norm_nonneg p.1.1)
  apply Real.le_of_forall_pos_le_add; intro delta hdelta
  have hC1 : 0 < C_l0 + 1 := Real.add_pos_of_nonneg_of_pos' hC0 Real.zero_lt_one
  let eps := delta * Real.inv (C_l0 + 1)
  have heps : 0 < eps := Real.mul_pos hdelta (Real.inv_pos hC1)
  -- Apply Freudenthal approximation to the list of M_φ-components in l0
  rcases freudenthal_approx (l0.map Prod.snd) heps with ⟨cs, hcs_comp, hcs_sum, hcs_approx⟩
  have hcs_proj := (sumAM_compProj cs hcs_comp (hcs_sum ▸ (amSpaceBL X φ).le_refl _)).2
  -- For each c ∈ cs, construct v_c ∈ Y0 with v_c.1 ≤ y and state ω_c when c ≠ 0
  have hstate : ∀ c : AMSpaceElem X φ, ∃ vc : Y0.toBanachLattice.carrier,
      Y.le vc.1 y ∧
      (c ∈ cs → sumReal (l0.map (fun p => (T0.toFun p.1).val (compProj c p.2))) ≤
        (T0.toFun vc).val c + eps * sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c))) := by
    intro c
    by_cases hmem : c ∈ cs
    · by_cases hc0 : c = AMSpaceElem.zero
      · refine ⟨Y0.toBanachLattice.zero, hy0, fun _ => ?_⟩
        rw [hc0]
        have hl : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
            sumReal (l.map (fun p => (T0.toFun p.1).val (compProj AMSpaceElem.zero p.2))) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p rest ih =>
            change (T0.toFun p.1).val (compProj AMSpaceElem.zero p.2) + sumReal (rest.map _) = 0
            rw [compProj_zero, (T0.toFun p.1).map_zero, ih, Real.add_zero]
        have hr1 : (T0.toFun Y0.toBanachLattice.zero).val AMSpaceElem.zero = 0 := DualALElem.map_zero _
        have hr2 : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
            sumReal (l.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.zero)) = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p rest ih =>
            change (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.zero + sumReal (rest.map _) = 0
            rw [DualALElem.map_zero, ih, Real.add_zero]
        rw [hl l0, hr1, hr2 l0, Real.mul_zero, Real.add_zero]; exact Real.le_refl 0
      · have hc : IsComp c := hcs_comp c hmem
        rcases exists_state_on_comp hc hc0 with ⟨ω, hω_add, hω_smul, hω_nonneg, hω_unit, hω_c, hω_band⟩
        -- Build vc = ∑_{(z, n) ∈ l0} ω(n) • z in Y0
        let vc : Y0.toBanachLattice.carrier :=
          l0.foldr (fun p acc => Y0.toBanachLattice.add (Y0.toBanachLattice.smul (ω p.2) p.1) acc) Y0.toBanachLattice.zero
        have hvc_val : vc.1 = sumY (l0.map (fun p => Y.smul (ω p.2) p.1.1)) := by
          have hgen : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
              (l.foldr (fun p acc => Y0.toBanachLattice.add (Y0.toBanachLattice.smul (ω p.2) p.1) acc) Y0.toBanachLattice.zero).1 =
              sumY (l.map (fun p => Y.smul (ω p.2) p.1.1)) := by
            intro l; induction l with
            | nil => rfl
            | cons p rest ih =>
              change Y.add (Y.smul (ω p.2) p.1.1) _ = Y.add (Y.smul (ω p.2) p.1.1) (sumY (rest.map _))
              rw [ih]
          exact hgen l0
        -- Show vc.1 ≤ y via tensorRel_contract_right!
        have hvc_le : Y.le vc.1 y := by
          have hcon := tensorRel_contract_right hrel ω hω_add hω_smul
          rw [List.map_append, sumY_append] at hcon
          have hlhs : sumY (([(y, AMSpaceElem.unit)]).map (fun p => Y.smul (ω p.2) p.1)) = y := by
            change Y.add (Y.smul (ω AMSpaceElem.unit) y) Y.zero = y
            rw [hω_unit, Y.one_smul, Y.toRealVecSpace.add_zero]
          have hrhs_neg : sumY ((((l0.map (fun p => (p.1.1, p.2))).map (fun q => (Y.neg q.1, q.2))).map
              (fun p => Y.smul (ω p.2) p.1))) = Y.neg vc.1 := by
            rw [hvc_val]
            have hgen : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
                sumY ((((l.map (fun p => (p.1.1, p.2))).map (fun q => (Y.neg q.1, q.2))).map
                  (fun p => Y.smul (ω p.2) p.1))) = Y.neg (sumY (l.map (fun p => Y.smul (ω p.2) p.1.1))) := by
              intro l; induction l with
              | nil => exact Y.neg_zero.symm
              | cons p rest ih =>
                change Y.add (Y.smul (ω p.2) (Y.neg p.1.1))
                    (sumY ((((rest.map (fun p => (p.1.1, p.2))).map (fun q => (Y.neg q.1, q.2))).map (fun p => Y.smul (ω p.2) p.1)))) =
                  Y.neg (Y.add (Y.smul (ω p.2) p.1.1) (sumY (rest.map (fun p => Y.smul (ω p.2) p.1.1))))
                rw [ih, Y.toRealVecSpace.smul_neg, Y.neg_add]
            exact hgen l0
          rw [hlhs, hrhs_neg] at hcon
          have hps_nn : Y.le Y.zero (sumY (ps.map (fun p => Y.smul (ω p.2) p.1))) := by
            apply sumY_nonneg; intro z hz
            have hgen : ∀ (l : List (Y.carrier × AMSpaceElem X φ)),
                (∀ q, q ∈ l → Y.le Y.zero q.1 ∧ AMSpaceElem.le AMSpaceElem.zero q.2) →
                z ∈ l.map (fun p => Y.smul (ω p.2) p.1) → Y.le Y.zero z := by
              intro l hl hmem'; induction l with
              | nil => cases hmem'
              | cons q rest ih =>
                cases hmem' with
                | head => exact Y.smul_nonneg (hω_nonneg (hl q (List.Mem.head rest)).2) (hl q (List.Mem.head rest)).1
                | tail _ htl => exact ih (fun r hr => hl r (List.Mem.tail q hr)) htl
            exact hgen ps hps hz
          rw [← hcon] at hps_nn
          have := Y.add_le_add_right hps_nn vc.1
          rwa [Y.zero_add, Y.add_assoc, Y.add_left_neg, Y.toRealVecSpace.add_zero] at this
        refine ⟨vc, hvc_le, fun _ => ?_⟩
        have hω_proj : ∀ n : AMSpaceElem X φ, ω (compProj c n) = ω n := fun n => by
          rw [compProj_eq hc.1]; exact (hω_band n).symm
        -- Now (T0 vc)(c) = ∑_{(z,n) ∈ l0} ω(n) * (T0 z)(c)
        have hT0_vc : (T0.toFun vc).val c = sumReal (l0.map (fun p => ω p.2 * (T0.toFun p.1).val c)) := by
          have hgen : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
              (T0.toFun (l.foldr (fun p acc => Y0.toBanachLattice.add (Y0.toBanachLattice.smul (ω p.2) p.1) acc) Y0.toBanachLattice.zero)).val c =
              sumReal (l.map (fun p => ω p.2 * (T0.toFun p.1).val c)) := by
            intro l; induction l with
            | nil =>
              change (T0.toFun Y0.toBanachLattice.zero).val c = 0
              rw [T0.map_zero]; rfl
            | cons p rest ih =>
              change (T0.toFun (Y0.toBanachLattice.add (Y0.toBanachLattice.smul (ω p.2) p.1) _)).val c =
                ω p.2 * (T0.toFun p.1).val c + sumReal (rest.map _)
              rw [T0.map_add, T0.map_smul]
              change ω p.2 * (T0.toFun p.1).val c + (T0.toFun _).val c = _
              rw [ih]
          exact hgen l0
        rw [hT0_vc, ← sumReal_map_mul_left, ← sumReal_map_add]
        apply sumReal_map_le l0; intro p hp
        rcases hcs_approx c hmem with ⟨hc', happrox⟩
        have hpn : p.2 ∈ l0.map Prod.snd := by
          have hgen : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ), p ∈ l → p.2 ∈ l.map Prod.snd := by
            intro l hl; induction l with
            | nil => cases hl
            | cons q rest ih =>
              cases hl with
              | head => exact List.Mem.head _
              | tail _ htl => exact List.Mem.tail _ (ih htl)
          exact hgen l0 hp
        rcases happrox p.2 hpn with ⟨t, hlow, hhigh⟩
        have hω_mono : ∀ {a b : AMSpaceElem X φ}, AMSpaceElem.le a b → ω a ≤ ω b := by
          intro a b hab
          have hd : AMSpaceElem.le AMSpaceElem.zero (AMSpaceElem.add b (AMSpaceElem.neg a)) := by
            have := (amSpaceBL X φ).add_le_add_right hab (AMSpaceElem.neg a)
            rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
          have h0 := hω_nonneg hd
          have hneg : ω (AMSpaceElem.neg a) = -ω a := by
            have h1 : AMSpaceElem.neg a = AMSpaceElem.smul (-1) a := (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul a
            rw [h1, hω_smul, Real.neg_mul, Real.one_mul]
          rw [hω_add, hneg] at h0
          have := Real.add_le_add_right h0 (ω a)
          rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
        have ht_le : t ≤ ω p.2 := by
          have := hω_mono hlow
          rw [hω_smul, hω_c, Real.mul_one, ← compProj_eq hc'.1, hω_proj] at this; exact this
        have hω_le : ω p.2 ≤ t + eps := by
          have := hω_mono hhigh
          rw [hω_smul, hω_c, Real.mul_one, ← compProj_eq hc'.1, hω_proj] at this; exact this
        -- |compProj c p.2 - ω(p.2) • c| ≤ eps • c
        let diff := AMSpaceElem.add (compProj c p.2) (AMSpaceElem.neg (AMSpaceElem.smul (ω p.2) c))
        have hdiff_le : AMSpaceElem.le diff (AMSpaceElem.smul eps c) := by
          intro x hx
          have h1 := hhigh x hx
          have h1' : (compProj c p.2).toFun x ≤ (t + eps) * c.toFun x := by
            rw [compProj_eq hc'.1]; exact h1
          change (compProj c p.2).toFun x + -(ω p.2 * c.toFun x) ≤ eps * c.toFun x
          have h2 : -(ω p.2 * c.toFun x) ≤ -(t * c.toFun x) :=
            Real.neg_le_neg (Real.mul_le_mul_of_nonneg_right ht_le (hc.1 x hx))
          have h3 := Real.add_le_add h1' h2
          have hr : (t + eps) * c.toFun x + -(t * c.toFun x) = eps * c.toFun x := by
            rw [Real.right_distrib, Real.add_comm (t * c.toFun x), Real.add_assoc, Real.add_right_neg, Real.add_zero]
          rwa [hr] at h3
        have hneg_diff_le : AMSpaceElem.le (AMSpaceElem.neg diff) (AMSpaceElem.smul eps c) := by
          intro x hx
          have h1 := hlow x hx
          have h1' : t * c.toFun x ≤ (compProj c p.2).toFun x := by
            rw [compProj_eq hc'.1]; exact h1
          change -((compProj c p.2).toFun x + -(ω p.2 * c.toFun x)) ≤ eps * c.toFun x
          rw [Real.neg_add, Real.neg_neg]
          have h2 : ω p.2 * c.toFun x ≤ (t + eps) * c.toFun x :=
            Real.mul_le_mul_of_nonneg_right hω_le (hc.1 x hx)
          have h3 := Real.add_le_add (Real.neg_le_neg h1') h2
          have hr : -(t * c.toFun x) + (t + eps) * c.toFun x = eps * c.toFun x := by
            rw [Real.right_distrib, ← Real.add_assoc, Real.add_left_neg, Real.zero_add]
          rwa [hr] at h3
        have habs_diff : AMSpaceElem.le ((amSpaceBL X φ).abs diff) (AMSpaceElem.smul eps c) :=
          (amSpaceBL X φ).sup_le hdiff_le hneg_diff_le
        -- (T0 p.1)(diff) ≤ (T0 |p.1|)(|diff|) ≤ (T0 |p.1|)(eps • c) = eps * (T0 |p.1|)(c)
        have hpos_p : Y0.toBanachLattice.le p.1 (Y0.toBanachLattice.abs p.1) := Y0.toBanachLattice.le_sup_left _ _
        have hneg_p : Y0.toBanachLattice.le (Y0.toBanachLattice.neg p.1) (Y0.toBanachLattice.abs p.1) := Y0.toBanachLattice.le_sup_right _ _
        have hTpos := T0.map_le hpos_p
        have hTneg := T0.map_le hneg_p
        rw [T0.map_neg] at hTneg
        have hTabs : DualALElem.le (DualALElem.sup (T0.toFun p.1) (DualALElem.neg (T0.toFun p.1)))
            (T0.toFun (Y0.toBanachLattice.abs p.1)) := DualALElem.sup_le hTpos hTneg
        have hdiff_bound : (T0.toFun p.1).val diff ≤ eps * (T0.toFun (Y0.toBanachLattice.abs p.1)).val c := by
          have hd_eq := (amSpaceBL X φ).posPart_sub_negPart diff
          have hval : (T0.toFun p.1).val diff = (T0.toFun p.1).val ((amSpaceBL X φ).posPart diff) +
              -(T0.toFun p.1).val ((amSpaceBL X φ).negPart diff) := by
            have := congrArg (T0.toFun p.1).val hd_eq
            rw [(T0.toFun p.1).map_add, (T0.toFun p.1).map_neg] at this; exact this.symm
          rw [hval]
          have hdp := (amSpaceBL X φ).le_sup_right diff AMSpaceElem.zero
          have hdn := (amSpaceBL X φ).le_sup_right (AMSpaceElem.neg diff) AMSpaceElem.zero
          calc (T0.toFun p.1).val ((amSpaceBL X φ).posPart diff) + -(T0.toFun p.1).val ((amSpaceBL X φ).negPart diff)
              ≤ (T0.toFun (Y0.toBanachLattice.abs p.1)).val ((amSpaceBL X φ).posPart diff) +
                (T0.toFun (Y0.toBanachLattice.abs p.1)).val ((amSpaceBL X φ).negPart diff) :=
                Real.add_le_add (hTpos _ hdp) (hTneg _ hdn)
            _ = (T0.toFun (Y0.toBanachLattice.abs p.1)).val ((amSpaceBL X φ).abs diff) := by
                rw [← (T0.toFun (Y0.toBanachLattice.abs p.1)).map_add]
                exact congrArg (T0.toFun (Y0.toBanachLattice.abs p.1)).val ((amSpaceBL X φ).posPart_add_negPart diff)
            _ ≤ (T0.toFun (Y0.toBanachLattice.abs p.1)).val (AMSpaceElem.smul eps c) := by
                have hnonneg : DualALElem.le DualALElem.zero (T0.toFun (Y0.toBanachLattice.abs p.1)) :=
                  T0.map_nonneg (Y0.toBanachLattice.abs_nonneg p.1)
                have hsub : AMSpaceElem.le AMSpaceElem.zero
                    (AMSpaceElem.add (AMSpaceElem.smul eps c) (AMSpaceElem.neg ((amSpaceBL X φ).abs diff))) := by
                  have := (amSpaceBL X φ).add_le_add_right habs_diff (AMSpaceElem.neg ((amSpaceBL X φ).abs diff))
                  rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
                have h0 := hnonneg _ hsub
                change 0 ≤ (T0.toFun (Y0.toBanachLattice.abs p.1)).val
                  (AMSpaceElem.add (AMSpaceElem.smul eps c) (AMSpaceElem.neg ((amSpaceBL X φ).abs diff))) at h0
                rw [DualALElem.map_add, DualALElem.map_neg] at h0
                have := Real.add_le_add_right h0 ((T0.toFun (Y0.toBanachLattice.abs p.1)).val ((amSpaceBL X φ).abs diff))
                rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
            _ = eps * (T0.toFun (Y0.toBanachLattice.abs p.1)).val c := DualALElem.map_smul _ _ _
        dsimp only [diff] at hdiff_bound
        rw [(T0.toFun p.1).map_add, (T0.toFun p.1).map_neg, (T0.toFun p.1).map_smul] at hdiff_bound
        have := Real.add_le_add_right hdiff_bound (ω p.2 * (T0.toFun p.1).val c)
        rw [Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.add_comm] at this
        exact this
    · exact ⟨Y0.toBanachLattice.zero, hy0, fun h => absurd h hmem⟩
  -- Define v0 = ⋁_{c ∈ cs} (vc c) ∨ 0 ∈ Y0
  let vc_fn : AMSpaceElem X φ → Y0.toBanachLattice.carrier := fun c => Classical.choose (hstate c)
  have hvc_spec : ∀ c, Y.le (vc_fn c).1 y ∧
      (c ∈ cs → sumReal (l0.map (fun p => (T0.toFun p.1).val (compProj c p.2))) ≤
        (T0.toFun (vc_fn c)).val c + eps * sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c))) :=
    fun c => Classical.choose_spec (hstate c)
  let v0 : Y0.toBanachLattice.carrier :=
    cs.foldr (fun c acc => Y0.toBanachLattice.sup (vc_fn c) acc) Y0.toBanachLattice.zero
  have hv0_nonneg : Y0.toBanachLattice.le Y0.toBanachLattice.zero v0 := by
    have hgen : ∀ l : List (AMSpaceElem X φ),
        Y0.toBanachLattice.le Y0.toBanachLattice.zero
          (l.foldr (fun c acc => Y0.toBanachLattice.sup (vc_fn c) acc) Y0.toBanachLattice.zero) := by
      intro l; induction l with
      | nil => exact Y0.toBanachLattice.le_refl _
      | cons c rest ih => exact Y0.toBanachLattice.le_trans ih (Y0.toBanachLattice.le_sup_right _ _)
    exact hgen cs
  have hv0_le_y : Y.le v0.1 y := by
    have hgen : ∀ l : List (AMSpaceElem X φ),
        Y.le (l.foldr (fun c acc => Y0.toBanachLattice.sup (vc_fn c) acc) Y0.toBanachLattice.zero).1 y := by
      intro l; induction l with
      | nil => exact hy0
      | cons c rest ih => exact Y.sup_le (hvc_spec c).1 ih
    exact hgen cs
  have hvc_le_v0 : ∀ c, c ∈ cs → Y0.toBanachLattice.le (vc_fn c) v0 := by
    intro c hc
    have hgen : ∀ l : List (AMSpaceElem X φ), c ∈ l →
        Y0.toBanachLattice.le (vc_fn c)
          (l.foldr (fun a acc => Y0.toBanachLattice.sup (vc_fn a) acc) Y0.toBanachLattice.zero) := by
      intro l hl; induction l with
      | nil => cases hl
      | cons a rest ih =>
        cases hl with
        | head => exact Y0.toBanachLattice.le_sup_left _ _
        | tail _ htl => exact Y0.toBanachLattice.le_trans (ih htl) (Y0.toBanachLattice.le_sup_right _ _)
    exact hgen cs hc
  -- Now sum over c ∈ cs!
  have heval_eq : evalT0 T0 l0 = sumReal (cs.map (fun c => sumReal (l0.map (fun p => (T0.toFun p.1).val (compProj c p.2))))) := by
    rw [sumReal_swap]
    have hl0_eq : ∀ p : Y0.toBanachLattice.carrier × AMSpaceElem X φ,
        (T0.toFun p.1).val p.2 = sumReal (cs.map (fun c => (T0.toFun p.1).val (compProj c p.2))) := by
      intro p
      have hdecomp : p.2 = sumAM (cs.map (fun c => compProj c p.2)) := by
        have h1 := hcs_proj p.2
        rw [hcs_sum, compProj_eq (unit_isComp (X := X) (φ := φ)).1, bandProj_unit_id] at h1
        exact h1
      have h1 : (T0.toFun p.1).val p.2 = (T0.toFun p.1).val (sumAM (cs.map (fun c => compProj c p.2))) :=
        congrArg (T0.toFun p.1).val hdecomp
      rw [h1, dualAL_val_sumAM]
      have hgen : ∀ l : List (AMSpaceElem X φ),
          sumReal ((l.map (fun c => compProj c p.2)).map (T0.toFun p.1).val) =
          sumReal (l.map (fun c => (T0.toFun p.1).val (compProj c p.2))) := by
        intro l; induction l with
        | nil => rfl
        | cons c rest ih =>
          change (T0.toFun p.1).val (compProj c p.2) + sumReal ((rest.map _).map _) =
            (T0.toFun p.1).val (compProj c p.2) + sumReal (rest.map _)
          rw [ih]
      exact hgen cs
    have hfold : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
        evalT0 T0 l = sumReal (l.map (fun p => (T0.toFun p.1).val p.2)) := by
      intro l; induction l with
      | nil => rfl
      | cons p rest ih =>
        change (T0.toFun p.1).val p.2 + evalT0 T0 rest = (T0.toFun p.1).val p.2 + sumReal (rest.map _)
        rw [ih]
    rw [hfold l0]
    have hgen2 : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
        sumReal (l.map (fun p => (T0.toFun p.1).val p.2)) =
        sumReal (l.map (fun p => sumReal (cs.map (fun c => (T0.toFun p.1).val (compProj c p.2))))) := by
      intro l; induction l with
      | nil => rfl
      | cons p rest ih =>
        change (T0.toFun p.1).val p.2 + sumReal (rest.map _) =
          sumReal (cs.map (fun c => (T0.toFun p.1).val (compProj c p.2))) + sumReal (rest.map _)
        rw [hl0_eq p, ih]
    exact hgen2 l0
  have hsum_bound : sumReal (cs.map (fun c => sumReal (l0.map (fun p => (T0.toFun p.1).val (compProj c p.2))))) ≤
      (T0.toFun v0).val AMSpaceElem.unit + eps * sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit)) := by
    have h1 : sumReal (cs.map (fun c => sumReal (l0.map (fun p => (T0.toFun p.1).val (compProj c p.2))))) ≤
        sumReal (cs.map (fun c => (T0.toFun v0).val c +
          eps * sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c)))) := by
      apply sumReal_map_le cs; intro c hc
      have hstep := (hvc_spec c).2 hc
      have hmono := T0.map_le (hvc_le_v0 c hc) c (hcs_comp c hc).1
      exact Real.le_trans hstep (Real.add_le_add_right hmono _)
    rw [sumReal_map_add, sumReal_map_mul_left, ← dualAL_val_sumAM, hcs_sum] at h1
    have h2 : sumReal (cs.map (fun c => sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c)))) =
        sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit)) := by
      rw [sumReal_swap]
      have hinner : ∀ p : Y0.toBanachLattice.carrier × AMSpaceElem X φ,
          sumReal (cs.map (fun c => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c)) =
          (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit := fun p => by
        rw [← dualAL_val_sumAM, hcs_sum]
      have hgen : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
          sumReal (l.map (fun p => sumReal (cs.map (fun c => (T0.toFun (Y0.toBanachLattice.abs p.1)).val c)))) =
          sumReal (l.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit)) := by
        intro l; induction l with
        | nil => rfl
        | cons p rest ih =>
          change sumReal (cs.map _) + sumReal (rest.map _) =
            (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit + sumReal (rest.map _)
          rw [hinner p, ih]
      exact hgen l0
    rwa [h2] at h1
  -- Finally bound (T0 v0)(e) ≤ ‖v0‖ ≤ ‖y‖ and (T0 |z|)(e) ≤ ‖z‖
  have hunit_norm : (AMSpaceElem.unit (X := X) (φ := φ)).amNorm ≤ 1 := by
    apply AMSpaceElem.amNorm_le _ Real.zero_le_one'
    intro x hx; change Real.abs (φ.toFun x) ≤ 1 * φ.toFun x
    rw [Real.one_mul, Real.abs_of_nonneg (φ.map_nonneg hx)]; exact Real.le_refl _
  have hT0v0 : (T0.toFun v0).val AMSpaceElem.unit ≤ Y.norm y := by
    have h1 := Real.le_trans (Real.le_abs_self _) (DualALElem.abs_val_le_dualNorm_of_norm_le_one (T0.toFun v0) hunit_norm)
    have h2 := T0.norm_map_le v0
    have h3 : T0.opNorm * Y.norm v0.1 ≤ Y.norm v0.1 := by
      have := Real.mul_le_mul_of_nonneg_right hT0 (Y.norm_nonneg v0.1); rwa [Real.one_mul] at this
    have h4 : Y.norm v0.1 ≤ Y.norm y := by
      apply Y.norm_mono_abs
      have hv0_0 : Y.le Y.zero v0.1 := hv0_nonneg
      have h1a : Y.sup v0.1 (Y.neg v0.1) = v0.1 := Y.abs_of_nonneg hv0_0
      have h2a : Y.sup y (Y.neg y) = y := Y.abs_of_nonneg hy0
      rw [h1a, h2a]; exact hv0_le_y
    exact Real.le_trans h1 (Real.le_trans h2 (Real.le_trans h3 h4))
  have hT0_l0 : sumReal (l0.map (fun p => (T0.toFun (Y0.toBanachLattice.abs p.1)).val AMSpaceElem.unit)) ≤ C_l0 := by
    apply sumReal_map_le l0; intro p _
    have h1 := Real.le_trans (Real.le_abs_self _)
      (DualALElem.abs_val_le_dualNorm_of_norm_le_one (T0.toFun (Y0.toBanachLattice.abs p.1)) hunit_norm)
    have h2 := T0.norm_map_le (Y0.toBanachLattice.abs p.1)
    have hnorm_abs : Y0.toBanachLattice.norm (Y0.toBanachLattice.abs p.1) = Y.norm p.1.1 := Y.norm_abs p.1.1
    rw [hnorm_abs] at h2
    have h3 : T0.opNorm * Y.norm p.1.1 ≤ Y.norm p.1.1 := by
      have := Real.mul_le_mul_of_nonneg_right hT0 (Y.norm_nonneg p.1.1); rwa [Real.one_mul] at this
    exact Real.le_trans h1 (Real.le_trans h2 h3)
  have hepsC : eps * C_l0 ≤ delta := by
    dsimp only [eps]
    have hle1 : C_l0 * Real.inv (C_l0 + 1) ≤ 1 := by
      have := Real.mul_le_mul_of_nonneg_right
        (by have := Real.add_le_add_left Real.zero_le_one' C_l0; rwa [Real.add_zero] at this)
        (Real.inv_pos hC1).1
      rwa [Real.mul_inv_cancel (Ne.symm hC1.2)] at this
    calc delta * Real.inv (C_l0 + 1) * C_l0
        = delta * (C_l0 * Real.inv (C_l0 + 1)) := by rw [Real.mul_assoc, Real.mul_comm (Real.inv (C_l0 + 1)) C_l0]
      _ ≤ delta * 1 := Real.mul_le_mul_of_nonneg_left hle1 hdelta.1
      _ = delta := Real.mul_one delta
  rw [heval_eq]
  exact Real.le_trans hsum_bound
    (Real.add_le_add hT0v0 (Real.le_trans (Real.mul_le_mul_of_nonneg_left hT0_l0 heps.1) hepsC))

-- Lotz's Theorem: Every dual AL-space M_φ^* is 1-injective!
theorem dualAL_isInjective (X : BanachLattice.{u}) (φ : PosNormFunc X) :
    IsInjective.{u, v} (dualALSpaceBL X φ) := by
  intro Y Y0 T0
  rw [Real.one_mul]
  by_cases hT0 : T0.opNorm = 0
  · -- Zero operator extends by 0
    refine ⟨{
      toFun := fun _ => DualALElem.zero
      map_add := fun _ _ => ((dualALSpaceBL X φ).zero_add _).symm
      map_smul := fun a _ => DualALElem.ext fun _ => (Real.mul_zero a).symm
      map_nonneg := fun _ => (dualALSpaceBL X φ).le_refl _
      bounded := ⟨0, Real.le_refl 0, fun y => by
        change (DualALElem.zero (X := X) (φ := φ)).dualNorm ≤ 0 * Y.norm y
        have h0 : (DualALElem.zero (X := X) (φ := φ)).dualNorm = 0 := (dualALSpaceBL X φ).norm_zero
        rw [h0, Real.zero_mul]; exact Real.le_refl 0⟩
    }, ?_, ?_⟩
    · intro y hy
      have h1 := T0.norm_map_le ⟨y, hy⟩
      rw [hT0, Real.zero_mul] at h1
      have h0 : (T0.toFun ⟨y, hy⟩).dualNorm = 0 := Real.le_antisymm h1 (DualALElem.dualNorm_nonneg _)
      exact ((dualALSpaceBL X φ).norm_eq_zero h0).symm
    · rw [hT0]
      exact PositiveOp.opNorm_le _ (Real.le_refl 0) fun y => by
        change (DualALElem.zero (X := X) (φ := φ)).dualNorm ≤ 0 * Y.norm y
        have h0 : (DualALElem.zero (X := X) (φ := φ)).dualNorm = 0 := (dualALSpaceBL X φ).norm_zero
        rw [h0, Real.zero_mul]; exact Real.le_refl 0
  · -- Positive norm case: normalize by α = T0.opNorm > 0
    let α := T0.opNorm
    have hαp : 0 < α := ⟨T0.opNorm_nonneg, Ne.symm hT0⟩
    let T0' : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ) := {
      toFun := fun y0 => DualALElem.smul (Real.inv α) (T0.toFun y0)
      map_add := fun y1 y2 => by rw [T0.map_add]; exact (dualALSpaceBL X φ).smul_add _ _ _
      map_smul := fun a y0 => by
        rw [T0.map_smul]
        exact DualALElem.ext fun m => by
          change Real.inv α * (a * (T0.toFun y0).val m) = a * (Real.inv α * (T0.toFun y0).val m)
          rw [← Real.mul_assoc, Real.mul_comm (Real.inv α) a, Real.mul_assoc]
      map_nonneg := fun hy => (dualALSpaceBL X φ).smul_nonneg (Real.inv_pos hαp).1 (T0.map_nonneg hy)
      bounded := ⟨1, Real.zero_le_one', fun y0 => by
        change (DualALElem.smul (Real.inv α) (T0.toFun y0)).dualNorm ≤ 1 * Y.norm y0.1
        have hsm : (DualALElem.smul (Real.inv α) (T0.toFun y0)).dualNorm =
            Real.abs (Real.inv α) * (T0.toFun y0).dualNorm := (dualALSpaceBL X φ).norm_smul _ _
        rw [hsm, Real.abs_of_nonneg (Real.inv_pos hαp).1, Real.one_mul]
        have h1 := Real.mul_le_mul_of_nonneg_left (T0.norm_map_le y0) (Real.inv_pos hαp).1
        have h1' : Real.inv α * (T0.toFun y0).dualNorm ≤ (Real.inv α * α) * Y.norm y0.1 := by
          rw [Real.mul_assoc]; exact h1
        have hinv : Real.inv α * α = 1 := by rw [Real.mul_comm, Real.mul_inv_cancel hT0]
        rw [hinv, Real.one_mul] at h1'; exact h1'⟩
    }
    have hT0'_norm : T0'.opNorm ≤ 1 := PositiveOp.opNorm_le T0' Real.zero_le_one' fun y0 => by
      change (DualALElem.smul (Real.inv α) (T0.toFun y0)).dualNorm ≤ 1 * Y.norm y0.1
      have hsm : (DualALElem.smul (Real.inv α) (T0.toFun y0)).dualNorm =
          Real.abs (Real.inv α) * (T0.toFun y0).dualNorm := (dualALSpaceBL X φ).norm_smul _ _
      rw [hsm, Real.abs_of_nonneg (Real.inv_pos hαp).1, Real.one_mul]
      have h1 := Real.mul_le_mul_of_nonneg_left (T0.norm_map_le y0) (Real.inv_pos hαp).1
      have h1' : Real.inv α * (T0.toFun y0).dualNorm ≤ (Real.inv α * α) * Y.norm y0.1 := by
        rw [Real.mul_assoc]; exact h1
      have hinv : Real.inv α * α = 1 := by rw [Real.mul_comm, Real.mul_inv_cancel hT0]
      rw [hinv, Real.one_mul] at h1'; exact h1'
    let V := algTensorVS Y (amSpaceBL X φ)
    let p := tensorSublinear Y X φ
    let embedL : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ) → AlgTensor Y (amSpaceBL X φ) :=
      fun l0 => Quotient.mk (tensorSetoid Y (amSpaceBL X φ)) (l0.map (fun p => (p.1.1, p.2)))
    let W : Subspace V := {
      mem := fun t => ∃ l0 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ), t = embedL l0
      zero_mem := ⟨[], rfl⟩
      add_mem := fun ⟨l1, h1⟩ ⟨l2, h2⟩ => ⟨l1 ++ l2, by
        rw [h1, h2]; exact Quotient.sound fun B => by
          change evalList B (l1.map _ ++ l2.map _) = evalList B ((l1 ++ l2).map _)
          rw [List.map_append]⟩
      smul_mem := fun a _ ⟨l0, h⟩ => ⟨l0.map (fun q => (Y0.toBanachLattice.smul a q.1, q.2)), by
        rw [h]; exact Quotient.sound fun B => by
          have heq : (l0.map (fun q => (Y0.toBanachLattice.smul a q.1, q.2))).map (fun q => (q.1.1, q.2)) =
              (l0.map (fun q => (q.1.1, q.2))).map (fun q => (Y.smul a q.1, q.2)) := by
            clear h
            induction l0 with
            | nil => rfl
            | cons q rest ih => simp only [List.map_cons]; exact congrArg _ ih
          rw [heq]⟩
    }
    -- Well-definedness of evalT0 T0' on W follows directly from evalT0_le_norm!
    have hwd : ∀ l1 l2 : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
        embedL l1 = embedL l2 → evalT0 T0' l1 = evalT0 T0' l2 := by
      intro l1 l2 heq
      have hzero : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
          embedL l = V.zero → evalT0 T0' l ≤ 0 := by
        intro l hl
        have hc0 : inPosCone (V.add (pureTensor Y.zero AMSpaceElem.unit) (V.neg (embedL l))) := by
          rw [hl]
          refine ⟨[], (fun q hq => by cases hq), ?_⟩
          exact Quotient.sound fun B => by
            rw [evalList_append]
            change (B.val Y.zero AMSpaceElem.unit + 0) + 0 = 0
            have h0 : B.val Y.zero AMSpaceElem.unit = 0 := by
              have := B.smul_left 0 Y.zero AMSpaceElem.unit
              rw [Y.toRealVecSpace.zero_smul, Real.zero_mul] at this; exact this
            rw [h0, Real.add_zero, Real.add_zero]
        have hle := evalT0_le_norm T0' hT0'_norm l (Y.le_refl Y.zero) hc0
        rwa [Y.norm_zero] at hle
      let ldiff := l1 ++ l2.map (fun q => (Y0.toBanachLattice.smul (-1) q.1, q.2))
      have hldiff : embedL ldiff = V.zero := by
        have h1 : embedL ldiff = V.add (embedL l1) (V.neg (embedL l2)) := by
          apply Quotient.sound; intro B
          dsimp only [ldiff]; rw [List.map_append, evalList_append, evalList_append, evalList_neg]
          congr 1
          have heq' : (l2.map (fun q => (Y0.toBanachLattice.smul (-1) q.1, q.2))).map (fun q => (q.1.1, q.2)) =
              (l2.map (fun q => (q.1.1, q.2))).map (fun q => (Y.smul (-1) q.1, q.2)) := by
            clear heq
            induction l2 with
            | nil => rfl
            | cons q rest ih => simp only [List.map_cons]; exact congrArg _ ih
          rw [heq', evalList_smul, Real.neg_mul, Real.one_mul]
        rw [h1, heq, V.add_right_neg]
      have hle1 := hzero ldiff hldiff
      dsimp only [ldiff] at hle1
      rw [evalT0_append, evalT0_smul, Real.neg_mul, Real.one_mul] at hle1
      have h1 : evalT0 T0' l1 ≤ evalT0 T0' l2 := by
        have := Real.add_le_add_right hle1 (evalT0 T0' l2)
        rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
      let ldiff2 := l2 ++ l1.map (fun q => (Y0.toBanachLattice.smul (-1) q.1, q.2))
      have hldiff2 : embedL ldiff2 = V.zero := by
        have h1' : embedL ldiff2 = V.add (embedL l2) (V.neg (embedL l1)) := by
          apply Quotient.sound; intro B
          dsimp only [ldiff2]; rw [List.map_append, evalList_append, evalList_append, evalList_neg]
          congr 1
          have heq' : ∀ l : List (Y0.toBanachLattice.carrier × AMSpaceElem X φ),
              (l.map (fun q => (Y0.toBanachLattice.smul (-1) q.1, q.2))).map (fun q => (q.1.1, q.2)) =
              (l.map (fun q => (q.1.1, q.2))).map (fun q => (Y.smul (-1) q.1, q.2)) := by
            intro l; induction l with
            | nil => rfl
            | cons q rest ih => simp only [List.map_cons]; exact congrArg _ ih
          rw [heq' l1, evalList_smul, Real.neg_mul, Real.one_mul]
        rw [h1', heq, V.add_right_neg]
      have hle2 := hzero ldiff2 hldiff2
      dsimp only [ldiff2] at hle2
      rw [evalT0_append, evalT0_smul, Real.neg_mul, Real.one_mul] at hle2
      have h2 : evalT0 T0' l2 ≤ evalT0 T0' l1 := by
        have := Real.add_le_add_right hle2 (evalT0 T0' l1)
        rwa [Real.zero_add, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this
      exact Real.le_antisymm h1 h2
    let f0 : V.carrier → Real := fun t =>
      if h : W.mem t then evalT0 T0' (Classical.choose h) else 0
    have hf0_eq : ∀ l0, f0 (embedL l0) = evalT0 T0' l0 := by
      intro l0; have hmem : W.mem (embedL l0) := ⟨l0, rfl⟩
      dsimp only [f0]; rw [dite_eq_left hmem]
      exact hwd _ l0 (Classical.choose_spec hmem).symm
    rcases hahn_banach p W f0
      (fun {t1 t2} ⟨l1, h1⟩ ⟨l2, h2⟩ => by
        have h12 : V.add t1 t2 = embedL (l1 ++ l2) := by
          rw [h1, h2]; exact Quotient.sound fun B => by
            change evalList B (l1.map _ ++ l2.map _) = evalList B ((l1 ++ l2).map _)
            rw [List.map_append]
        rw [h12, h1, h2, hf0_eq, hf0_eq, hf0_eq, evalT0_append])
      (fun a {t} ⟨l0, h⟩ => by
        have ha : V.smul a t = embedL (l0.map (fun q => (Y0.toBanachLattice.smul a q.1, q.2))) := by
          rw [h]; exact Quotient.sound fun B => by
            have heq : (l0.map (fun q => (Y0.toBanachLattice.smul a q.1, q.2))).map (fun q => (q.1.1, q.2)) =
                (l0.map (fun q => (q.1.1, q.2))).map (fun q => (Y.smul a q.1, q.2)) := by
              clear h; induction l0 with
              | nil => rfl
              | cons q rest ih => simp only [List.map_cons]; exact congrArg _ ih
            rw [heq]
        rw [ha, h, hf0_eq, hf0_eq, evalT0_smul])
      (fun {t} ⟨l0, h⟩ => by
        rw [h, hf0_eq]
        dsimp only [p, tensorSublinear]
        apply Real.le_sInf; rintro r ⟨y, hy0, hc, hr⟩
        rw [hr]; exact evalT0_le_norm T0' hT0'_norm l0 hy0 hc)
      with ⟨Bfun, hB_add, hB_smul, hB_le, hB_ext⟩
    -- Build T' : Y → M_φ^* from Bfun(y ⊗ m)
    have hB_bound : ∀ (y : Y.carrier) (m : AMSpaceElem X φ), Real.abs (Bfun (pureTensor y m)) ≤ Y.norm y * m.amNorm := by
      intro y m
      have hpos_m : ∀ (m' : AMSpaceElem X φ), Bfun (pureTensor y m') ≤ Y.norm y * m'.amNorm := by
        intro m'
        let ydom := Y.smul m'.amNorm (Y.abs y)
        have hydom0 : Y.le Y.zero ydom := Y.smul_nonneg (AMSpaceElem.amNorm_nonneg m') (Y.abs_nonneg y)
        let m1 := AMSpaceElem.add (AMSpaceElem.smul m'.amNorm AMSpaceElem.unit) (AMSpaceElem.neg m')
        let m2 := AMSpaceElem.add (AMSpaceElem.smul m'.amNorm AMSpaceElem.unit) m'
        have hm1 : AMSpaceElem.le AMSpaceElem.zero m1 := by
          have := (amSpaceBL X φ).add_le_add_right (le_amNorm_smul_unit' m') (AMSpaceElem.neg m')
          rwa [(amSpaceBL X φ).toRealVecSpace.add_right_neg] at this
        have hm2 : AMSpaceElem.le AMSpaceElem.zero m2 := by
          have h := le_amNorm_smul_unit' (AMSpaceElem.neg m')
          have hnorm : (AMSpaceElem.neg m').amNorm = m'.amNorm := by
            have := (amSpaceBL X φ).norm_smul (-1) m'
            rw [← (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
                Real.abs_of_nonneg Real.zero_le_one', Real.one_mul] at this
            exact this
          rw [hnorm] at h
          have := (amSpaceBL X φ).add_le_add_right h m'
          rwa [(amSpaceBL X φ).add_left_neg] at this
        have hcone : inPosCone (V.add (pureTensor ydom AMSpaceElem.unit) (V.neg (pureTensor y m'))) := by
          refine ⟨[(Y.posPart y, m1), (Y.negPart y, m2)], ?_, ?_⟩
          · intro q hq; cases hq with
            | head => exact ⟨Y.le_sup_right _ _, hm1⟩
            | tail _ h1 =>
              cases h1 with
              | head => exact ⟨Y.le_sup_right _ _, hm2⟩
              | tail _ h2 => cases h2
          · apply Quotient.sound; intro B
            rw [evalList_append]
            change (B.val ydom AMSpaceElem.unit + 0) + (B.val (Y.neg y) m' + 0) =
              B.val (Y.posPart y) m1 + (B.val (Y.negPart y) m2 + 0)
            rw [Real.add_zero, Real.add_zero, Real.add_zero]
            dsimp only [ydom, m1, m2]
            rw [B.smul_left, ← Y.posPart_add_negPart y, B.add_left, Real.left_distrib,
                B.add_right, B.smul_right, B.add_right, B.smul_right]
            have hneg_m : B.val (Y.posPart y) (AMSpaceElem.neg m') = -B.val (Y.posPart y) m' := by
              have h1 : AMSpaceElem.neg m' = AMSpaceElem.smul (-1) m' :=
                (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m'
              rw [h1, B.smul_right, Real.neg_mul, Real.one_mul]
            have hneg_y : B.val (Y.neg y) m' = -B.val (Y.posPart y) m' + B.val (Y.negPart y) m' := by
              have h1 := congrArg (fun z => B.val z m') (Y.posPart_sub_negPart y)
              rw [B.add_left] at h1
              have hny : B.val (Y.neg y) m' = -B.val y m' := by
                rw [Y.toRealVecSpace.neg_eq_neg_one_smul, B.smul_left, Real.neg_mul, Real.one_mul]
              have hnn : B.val (Y.neg (Y.negPart y)) m' = -B.val (Y.negPart y) m' := by
                rw [Y.toRealVecSpace.neg_eq_neg_one_smul, B.smul_left, Real.neg_mul, Real.one_mul]
              rw [hny, ← h1, hnn, Real.neg_add, Real.neg_neg]
            rw [hneg_m, hneg_y]
            let a := m'.amNorm * B.val (Y.posPart y) AMSpaceElem.unit
            let b := m'.amNorm * B.val (Y.negPart y) AMSpaceElem.unit
            let c := -B.val (Y.posPart y) m'
            let d := B.val (Y.negPart y) m'
            calc (a + b) + (c + d) = a + (b + (c + d)) := Real.add_assoc _ _ _
              _ = a + (c + (b + d)) := by congr 1; rw [← Real.add_assoc b, Real.add_comm b c, Real.add_assoc c]
              _ = (a + c) + (b + d) := (Real.add_assoc _ _ _).symm
        have hle_p : p.toFun (pureTensor y m') ≤ Y.norm ydom := by
          dsimp only [p, tensorSublinear]
          exact Real.sInf_le ⟨ydom, hydom0, hcone, rfl⟩
        have hle := Real.le_trans (hB_le (pureTensor y m')) hle_p
        dsimp only [ydom] at hle
        rw [Y.norm_smul, Real.abs_of_nonneg (AMSpaceElem.amNorm_nonneg m'), Y.norm_abs, Real.mul_comm] at hle
        exact hle
      rw [Real.abs_le]
      constructor
      · have h1 := hpos_m (AMSpaceElem.neg m)
        have hnorm : (AMSpaceElem.neg m).amNorm = m.amNorm := by
          have := (amSpaceBL X φ).norm_smul (-1) m
          rw [← (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
              Real.abs_of_nonneg Real.zero_le_one', Real.one_mul] at this
          exact this
        have hneg_t : pureTensor y (AMSpaceElem.neg m) = V.smul (-1) (pureTensor y m) :=
          Quotient.sound fun B => by
            change B.val y (AMSpaceElem.neg m) + 0 = B.val (Y.smul (-1) y) m + 0
            have h1 : AMSpaceElem.neg m = AMSpaceElem.smul (-1) m :=
              (amSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul m
            rw [h1, B.smul_right, B.smul_left]
        rw [hnorm, hneg_t, hB_smul, Real.neg_mul, Real.one_mul] at h1
        have := Real.neg_le_neg h1; rwa [Real.neg_neg] at this
      · exact hpos_m m
    let Tfun : Y.carrier → DualALElem X φ := fun y => {
      val := fun m => α * Bfun (pureTensor y m)
      map_add := fun m1 m2 => by
        have h : pureTensor y (AMSpaceElem.add m1 m2) = V.add (pureTensor y m1) (pureTensor y m2) :=
          Quotient.sound fun B => by
            rw [evalList_append]
            change B.val y (AMSpaceElem.add m1 m2) + 0 = (B.val y m1 + 0) + (B.val y m2 + 0)
            rw [B.add_right, Real.add_zero, Real.add_zero, Real.add_zero]
        rw [h, hB_add, Real.left_distrib]
      map_smul := fun a m => by
        have h : pureTensor y (AMSpaceElem.smul a m) = V.smul a (pureTensor y m) :=
          Quotient.sound fun B => by
            change B.val y (AMSpaceElem.smul a m) + 0 = B.val (Y.smul a y) m + 0
            rw [B.smul_right, B.smul_left]
        rw [h, hB_smul, ← Real.mul_assoc, Real.mul_comm α a, Real.mul_assoc]
      bounded := ⟨α * Y.norm y, Real.mul_nonneg hαp.1 (Y.norm_nonneg y), fun m => by
        rw [Real.abs_mul, Real.abs_of_nonneg hαp.1, Real.mul_assoc]
        exact Real.mul_le_mul_of_nonneg_left (hB_bound y m) hαp.1⟩
    }
    let T : PositiveOp Y (dualALSpaceBL X φ) := {
      toFun := Tfun
      map_add := fun y1 y2 => DualALElem.ext fun m => by
        change α * Bfun (pureTensor (Y.add y1 y2) m) = α * Bfun (pureTensor y1 m) + α * Bfun (pureTensor y2 m)
        have h : pureTensor (Y.add y1 y2) m = V.add (pureTensor y1 m) (pureTensor y2 m) :=
          Quotient.sound fun B => by
            rw [evalList_append]
            change B.val (Y.add y1 y2) m + 0 = (B.val y1 m + 0) + (B.val y2 m + 0)
            rw [B.add_left, Real.add_zero, Real.add_zero, Real.add_zero]
        rw [h, hB_add, Real.left_distrib]
      map_smul := fun a y => DualALElem.ext fun m => by
        change α * Bfun (pureTensor (Y.smul a y) m) = a * (α * Bfun (pureTensor y m))
        have h : pureTensor (Y.smul a y) m = V.smul a (pureTensor y m) := rfl
        rw [h, hB_smul, ← Real.mul_assoc, Real.mul_comm α a, Real.mul_assoc]
      map_nonneg := fun {y} hy m hm => by
        change 0 ≤ α * Bfun (pureTensor y m)
        apply Real.mul_nonneg hαp.1
        have hcone : inPosCone (V.add (pureTensor Y.zero AMSpaceElem.unit) (V.neg (V.neg (pureTensor y m)))) := by
          refine ⟨[(y, m)], (fun q hq => by cases hq with | head => exact ⟨hy, hm⟩ | tail _ h => cases h), ?_⟩
          apply Quotient.sound; intro B
          rw [evalList_append, evalList_neg, evalList_neg, Real.neg_neg]
          change (B.val Y.zero AMSpaceElem.unit + 0) + (B.val y m + 0) = B.val y m + 0
          have h0 : B.val Y.zero AMSpaceElem.unit = 0 := by
            have := B.smul_left 0 Y.zero AMSpaceElem.unit
            rw [Y.toRealVecSpace.zero_smul, Real.zero_mul] at this; exact this
          rw [h0, Real.add_zero, Real.zero_add]
        have hle_p : p.toFun (V.neg (pureTensor y m)) ≤ Y.norm Y.zero := by
          dsimp only [p, tensorSublinear]
          exact Real.sInf_le ⟨Y.zero, Y.le_refl _, hcone, rfl⟩
        have hle := Real.le_trans (hB_le (V.neg (pureTensor y m))) hle_p
        rw [Y.norm_zero, V.neg_eq_neg_one_smul, hB_smul, Real.neg_mul, Real.one_mul] at hle
        have := Real.neg_le_neg hle; rwa [Real.neg_neg, Real.neg_zero] at this
      bounded := ⟨α, hαp.1, fun y => by
        apply DualALElem.dualNorm_le_of_bound _ (Real.mul_nonneg hαp.1 (Y.norm_nonneg y))
        intro m hm
        change Real.abs (α * Bfun (pureTensor y m)) ≤ α * Y.norm y
        rw [Real.abs_mul, Real.abs_of_nonneg hαp.1]
        apply Real.mul_le_mul_of_nonneg_left _ hαp.1
        calc Real.abs (Bfun (pureTensor y m)) ≤ Y.norm y * m.amNorm := hB_bound y m
          _ ≤ Y.norm y * 1 := Real.mul_le_mul_of_nonneg_left hm (Y.norm_nonneg y)
          _ = Y.norm y := Real.mul_one _⟩
    }
    refine ⟨T, ?_, ?_⟩
    · intro y hy
      apply DualALElem.ext; intro m
      change α * Bfun (pureTensor y m) = (T0.toFun ⟨y, hy⟩).val m
      have hmem : W.mem (pureTensor y m) := ⟨[(⟨y, hy⟩, m)], rfl⟩
      have hext := hB_ext (pureTensor y m) hmem
      have hf : f0 (pureTensor y m) = evalT0 T0' [(⟨y, hy⟩, m)] := hf0_eq [(⟨y, hy⟩, m)]
      rw [hext, hf]
      change α * (Real.inv α * (T0.toFun ⟨y, hy⟩).val m + 0) = (T0.toFun ⟨y, hy⟩).val m
      rw [Real.add_zero, ← Real.mul_assoc, Real.mul_inv_cancel hT0, Real.one_mul]
    · exact PositiveOp.opNorm_le T hαp.1 fun y => by
        apply DualALElem.dualNorm_le_of_bound _ (Real.mul_nonneg hαp.1 (Y.norm_nonneg y))
        intro m hm
        change Real.abs (α * Bfun (pureTensor y m)) ≤ α * Y.norm y
        rw [Real.abs_mul, Real.abs_of_nonneg hαp.1]
        apply Real.mul_le_mul_of_nonneg_left _ hαp.1
        calc Real.abs (Bfun (pureTensor y m)) ≤ Y.norm y * m.amNorm := hB_bound y m
          _ ≤ Y.norm y * 1 := Real.mul_le_mul_of_nonneg_left hm (Y.norm_nonneg y)
          _ = Y.norm y := Real.mul_one _

end LotzInjectivity

end DualALSpace

-- ============================================================================
-- SECTION 8: AMBIENT 1-INJECTIVE SPACE Z, ULTRAFILTER MINIMAL PROJECTION,
--            AND RESOLUTION OF PROBLEM 4.5 (KUSRAEV)
-- ============================================================================

section InjectiveEnvelopeConstruction

universe u v

-- Zero positive contractive functional (ensures PosNormFunc X is always inhabited)
def zeroPosNormFunc (X : BanachLattice.{u}) : PosNormFunc X where
  toFun _ := 0
  map_add _ _ := (Real.add_zero 0).symm
  map_smul a _ := (Real.mul_zero a).symm
  map_nonneg _ := Real.le_refl 0
  le_norm {x} _ := X.norm_nonneg x

-- Ambient ℓ_∞-product Z = (⊕_{φ ∈ B_{X^*}^+} M_φ^*)_{ℓ_∞}
structure AmbientDualSpace (X : BanachLattice.{u}) where
  coord : (φ : PosNormFunc X) → DualALElem X φ
  bounded : ∃ B : Real, 0 ≤ B ∧ ∀ φ : PosNormFunc X, (coord φ).dualNorm ≤ B

namespace AmbientDualSpace

variable {X : BanachLattice.{u}}

theorem ext {z1 z2 : AmbientDualSpace X} (h : ∀ φ, z1.coord φ = z2.coord φ) : z1 = z2 := by
  cases z1; cases z2; simp only [mk.injEq]; exact funext h

def zero : AmbientDualSpace X where
  coord _ := DualALElem.zero
  bounded := ⟨0, Real.le_refl 0, fun φ => by
    have h0 : (DualALElem.zero (X := X) (φ := φ)).dualNorm = 0 := (dualALSpaceBL X φ).norm_zero
    rw [h0]; exact Real.le_refl 0⟩

def add (z1 z2 : AmbientDualSpace X) : AmbientDualSpace X where
  coord φ := DualALElem.add (z1.coord φ) (z2.coord φ)
  bounded := by
    rcases z1.bounded with ⟨B1, hB1, h1⟩
    rcases z2.bounded with ⟨B2, hB2, h2⟩
    refine ⟨B1 + B2, by have := Real.add_le_add hB1 hB2; rwa [Real.add_zero] at this, fun φ => ?_⟩
    exact Real.le_trans ((dualALSpaceBL X φ).norm_add_le (z1.coord φ) (z2.coord φ))
      (Real.add_le_add (h1 φ) (h2 φ))

def neg (z : AmbientDualSpace X) : AmbientDualSpace X where
  coord φ := DualALElem.neg (z.coord φ)
  bounded := by
    rcases z.bounded with ⟨B, hB, h⟩
    refine ⟨B, hB, fun φ => ?_⟩
    have hnorm : (DualALElem.neg (z.coord φ)).dualNorm = (z.coord φ).dualNorm := by
      have h1 := (dualALSpaceBL X φ).norm_smul (-1) (z.coord φ)
      rw [← (dualALSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
          Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul] at h1
      exact h1
    rw [hnorm]; exact h φ

noncomputable def smul (a : Real) (z : AmbientDualSpace X) : AmbientDualSpace X where
  coord φ := DualALElem.smul a (z.coord φ)
  bounded := by
    rcases z.bounded with ⟨B, hB, h⟩
    refine ⟨Real.abs a * B, Real.mul_nonneg (Real.abs_nonneg a) hB, fun φ => ?_⟩
    have h1 : (DualALElem.smul a (z.coord φ)).dualNorm = Real.abs a * (z.coord φ).dualNorm :=
      (dualALSpaceBL X φ).norm_smul a (z.coord φ)
    rw [h1]; exact Real.mul_le_mul_of_nonneg_left (h φ) (Real.abs_nonneg a)

def le (z1 z2 : AmbientDualSpace X) : Prop :=
  ∀ φ : PosNormFunc X, DualALElem.le (z1.coord φ) (z2.coord φ)

noncomputable def sup (z1 z2 : AmbientDualSpace X) : AmbientDualSpace X where
  coord φ := DualALElem.sup (z1.coord φ) (z2.coord φ)
  bounded := by
    rcases z1.bounded with ⟨B1, hB1, h1⟩
    rcases z2.bounded with ⟨B2, hB2, h2⟩
    refine ⟨B1 + B2, by have := Real.add_le_add hB1 hB2; rwa [Real.add_zero] at this, fun φ => ?_⟩
    have habs : (dualALSpaceBL X φ).le ((dualALSpaceBL X φ).abs (DualALElem.sup (z1.coord φ) (z2.coord φ)))
        ((dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ))) := by
      apply (dualALSpaceBL X φ).sup_le
      · apply (dualALSpaceBL X φ).sup_le
        · have h := (dualALSpaceBL X φ).add_le_add_left ((dualALSpaceBL X φ).abs_nonneg (z2.coord φ)) ((dualALSpaceBL X φ).abs (z1.coord φ))
          rw [(dualALSpaceBL X φ).toRealVecSpace.add_zero] at h
          exact (dualALSpaceBL X φ).le_trans ((dualALSpaceBL X φ).le_sup_left _ _) h
        · have h := (dualALSpaceBL X φ).add_le_add_right ((dualALSpaceBL X φ).abs_nonneg (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ))
          rw [(dualALSpaceBL X φ).zero_add] at h
          exact (dualALSpaceBL X φ).le_trans ((dualALSpaceBL X φ).le_sup_left _ _) h
      · have hle1 : (dualALSpaceBL X φ).le (DualALElem.neg (DualALElem.sup (z1.coord φ) (z2.coord φ))) (DualALElem.neg (z1.coord φ)) :=
          (dualALSpaceBL X φ).neg_le_neg (DualALElem.le_sup_left _ _)
        have h := (dualALSpaceBL X φ).add_le_add_left ((dualALSpaceBL X φ).abs_nonneg (z2.coord φ)) ((dualALSpaceBL X φ).abs (z1.coord φ))
        rw [(dualALSpaceBL X φ).toRealVecSpace.add_zero] at h
        exact (dualALSpaceBL X φ).le_trans hle1 ((dualALSpaceBL X φ).le_trans ((dualALSpaceBL X φ).le_sup_right _ _) h)
    have hnorm := (dualALSpaceBL X φ).norm_mono_abs (x := (dualALSpaceBL X φ).abs (DualALElem.sup (z1.coord φ) (z2.coord φ)))
      (y := (dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ))) (by
        have h1a : (dualALSpaceBL X φ).sup ((dualALSpaceBL X φ).abs (DualALElem.sup (z1.coord φ) (z2.coord φ)))
            ((dualALSpaceBL X φ).neg ((dualALSpaceBL X φ).abs (DualALElem.sup (z1.coord φ) (z2.coord φ)))) =
            (dualALSpaceBL X φ).abs (DualALElem.sup (z1.coord φ) (z2.coord φ)) :=
          (dualALSpaceBL X φ).abs_of_nonneg ((dualALSpaceBL X φ).abs_nonneg _)
        have h2a : (dualALSpaceBL X φ).sup
            ((dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ)))
            ((dualALSpaceBL X φ).neg ((dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ)))) =
            (dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ)) :=
          (dualALSpaceBL X φ).abs_of_nonneg (by
            have := (dualALSpaceBL X φ).add_le_add ((dualALSpaceBL X φ).abs_nonneg (z1.coord φ)) ((dualALSpaceBL X φ).abs_nonneg (z2.coord φ))
            rwa [(dualALSpaceBL X φ).zero_add] at this)
        rw [h1a, h2a]; exact habs)
    rw [(dualALSpaceBL X φ).norm_abs] at hnorm
    calc (DualALElem.sup (z1.coord φ) (z2.coord φ)).dualNorm
        ≤ ((dualALSpaceBL X φ).add ((dualALSpaceBL X φ).abs (z1.coord φ)) ((dualALSpaceBL X φ).abs (z2.coord φ))).dualNorm := hnorm
      _ ≤ ((dualALSpaceBL X φ).abs (z1.coord φ)).dualNorm + ((dualALSpaceBL X φ).abs (z2.coord φ)).dualNorm :=
          (dualALSpaceBL X φ).norm_add_le _ _
      _ = (z1.coord φ).dualNorm + (z2.coord φ).dualNorm := by
          have ha1 : ((dualALSpaceBL X φ).abs (z1.coord φ)).dualNorm = (z1.coord φ).dualNorm :=
            (dualALSpaceBL X φ).norm_abs (z1.coord φ)
          have ha2 : ((dualALSpaceBL X φ).abs (z2.coord φ)).dualNorm = (z2.coord φ).dualNorm :=
            (dualALSpaceBL X φ).norm_abs (z2.coord φ)
          rw [ha1, ha2]
      _ ≤ B1 + B2 := Real.add_le_add (h1 φ) (h2 φ)

noncomputable def ambientNorm (z : AmbientDualSpace X) : Real :=
  Real.sSup (fun r : Real => ∃ φ : PosNormFunc X, r = (z.coord φ).dualNorm)
    ⟨(z.coord (zeroPosNormFunc X)).dualNorm, zeroPosNormFunc X, rfl⟩
    (let ⟨B, _, hB⟩ := z.bounded; ⟨B, fun _ ⟨φ, hr⟩ => hr ▸ hB φ⟩)

theorem coord_norm_le (z : AmbientDualSpace X) (φ : PosNormFunc X) :
    (z.coord φ).dualNorm ≤ z.ambientNorm :=
  Real.le_sSup ⟨φ, rfl⟩

theorem ambientNorm_nonneg (z : AmbientDualSpace X) : 0 ≤ z.ambientNorm :=
  Real.le_trans (DualALElem.dualNorm_nonneg _) (coord_norm_le z (zeroPosNormFunc X))

theorem ambientNorm_le (z : AmbientDualSpace X) {B : Real}
    (hB : ∀ φ : PosNormFunc X, (z.coord φ).dualNorm ≤ B) : z.ambientNorm ≤ B :=
  Real.sSup_le fun _ ⟨φ, hr⟩ => hr ▸ hB φ

end AmbientDualSpace

noncomputable abbrev ambientBL (X : BanachLattice.{u}) : BanachLattice.{u} where
  carrier := AmbientDualSpace X
  zero := AmbientDualSpace.zero
  add := AmbientDualSpace.add
  neg := AmbientDualSpace.neg
  smul := AmbientDualSpace.smul
  add_comm z1 z2 := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).add_comm (z1.coord φ) (z2.coord φ)
  add_assoc z1 z2 z3 := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).add_assoc (z1.coord φ) (z2.coord φ) (z3.coord φ)
  zero_add z := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).zero_add (z.coord φ)
  add_left_neg z := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).add_left_neg (z.coord φ)
  one_smul z := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).one_smul (z.coord φ)
  mul_smul a b z := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).mul_smul a b (z.coord φ)
  smul_add a z1 z2 := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).smul_add a (z1.coord φ) (z2.coord φ)
  add_smul a b z := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).add_smul a b (z.coord φ)
  le := AmbientDualSpace.le
  le_refl z φ := (dualALSpaceBL X φ).le_refl (z.coord φ)
  le_antisymm h1 h2 := AmbientDualSpace.ext fun φ => (dualALSpaceBL X φ).le_antisymm (h1 φ) (h2 φ)
  le_trans h1 h2 φ := (dualALSpaceBL X φ).le_trans (h1 φ) (h2 φ)
  add_le_add_right h z φ := (dualALSpaceBL X φ).add_le_add_right (h φ) (z.coord φ)
  smul_nonneg ha hz φ := (dualALSpaceBL X φ).smul_nonneg ha (hz φ)
  sup := AmbientDualSpace.sup
  le_sup_left z1 z2 φ := (dualALSpaceBL X φ).le_sup_left (z1.coord φ) (z2.coord φ)
  le_sup_right z1 z2 φ := (dualALSpaceBL X φ).le_sup_right (z1.coord φ) (z2.coord φ)
  sup_le h1 h2 φ := (dualALSpaceBL X φ).sup_le (h1 φ) (h2 φ)
  norm := AmbientDualSpace.ambientNorm
  norm_nonneg := AmbientDualSpace.ambientNorm_nonneg
  norm_eq_zero {z} hz := AmbientDualSpace.ext fun φ =>
    (dualALSpaceBL X φ).norm_eq_zero (Real.le_antisymm (hz ▸ AmbientDualSpace.coord_norm_le z φ) (DualALElem.dualNorm_nonneg _))
  norm_smul a z := by
    apply Real.le_antisymm
    · apply AmbientDualSpace.ambientNorm_le; intro φ
      change (DualALElem.smul a (z.coord φ)).dualNorm ≤ Real.abs a * z.ambientNorm
      have h1 : (DualALElem.smul a (z.coord φ)).dualNorm = Real.abs a * (z.coord φ).dualNorm :=
        (dualALSpaceBL X φ).norm_smul a (z.coord φ)
      rw [h1]
      exact Real.mul_le_mul_of_nonneg_left (AmbientDualSpace.coord_norm_le z φ) (Real.abs_nonneg a)
    · by_cases ha : a = 0
      · subst ha; rw [Real.abs_of_nonneg (Real.le_refl 0), Real.zero_mul]; exact AmbientDualSpace.ambientNorm_nonneg _
      · have hap : 0 < Real.abs a := ⟨Real.abs_nonneg a, fun h => ha (by
          have hle : Real.abs a ≤ 0 := h.symm ▸ Real.le_refl 0
          rw [Real.abs_le, Real.neg_zero] at hle; exact Real.le_antisymm hle.2 hle.1)⟩
        have hle : z.ambientNorm ≤ Real.inv (Real.abs a) * (AmbientDualSpace.smul a z).ambientNorm := by
          apply AmbientDualSpace.ambientNorm_le; intro φ
          have h1 := AmbientDualSpace.coord_norm_le (AmbientDualSpace.smul a z) φ
          have hsm : (DualALElem.smul a (z.coord φ)).dualNorm = Real.abs a * (z.coord φ).dualNorm :=
            (dualALSpaceBL X φ).norm_smul a (z.coord φ)
          change (DualALElem.smul a (z.coord φ)).dualNorm ≤ _ at h1
          rw [hsm] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.inv_pos hap).1
          have hinv : Real.inv (Real.abs a) * Real.abs a = 1 := by
            rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hap.2)]
          rw [← Real.mul_assoc, hinv, Real.one_mul] at h2; exact h2
        have h3 := Real.mul_le_mul_of_nonneg_left hle hap.1
        rwa [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hap.2), Real.one_mul] at h3
  norm_add_le z1 z2 := AmbientDualSpace.ambientNorm_le _ fun φ =>
    Real.le_trans ((dualALSpaceBL X φ).norm_add_le (z1.coord φ) (z2.coord φ))
      (Real.add_le_add (AmbientDualSpace.coord_norm_le z1 φ) (AmbientDualSpace.coord_norm_le z2 φ))
  norm_mono_abs {z1 z2} h := AmbientDualSpace.ambientNorm_le _ fun φ =>
    Real.le_trans ((dualALSpaceBL X φ).norm_mono_abs (h φ)) (AmbientDualSpace.coord_norm_le z2 φ)
  complete s hs := by
    have hcoord : ∀ φ : PosNormFunc X, ∃ f : DualALElem X φ, ∀ eps : Real, 0 < eps →
        ∃ N : Nat, ∀ n, N ≤ n → (DualALElem.add ((s n).coord φ) (DualALElem.neg f)).dualNorm ≤ eps := fun φ =>
      (dualALSpaceBL X φ).complete (fun n => (s n).coord φ) fun eps heps => by
        rcases hs eps heps with ⟨N, hN⟩
        exact ⟨N, fun j k hj hk => Real.le_trans (AmbientDualSpace.coord_norm_le (AmbientDualSpace.add (s j) (AmbientDualSpace.neg (s k))) φ) (hN j k hj hk)⟩
    let limCoord : (φ : PosNormFunc X) → DualALElem X φ := fun φ => Classical.choose (hcoord φ)
    have hlimCoord : ∀ φ eps, 0 < eps → ∃ N : Nat, ∀ n, N ≤ n →
        (DualALElem.add ((s n).coord φ) (DualALElem.neg (limCoord φ))).dualNorm ≤ eps :=
      fun φ => Classical.choose_spec (hcoord φ)
    rcases hs 1 Real.zero_lt_one with ⟨N0, hN0⟩
    have hbdd : ∃ B : Real, 0 ≤ B ∧ ∀ φ : PosNormFunc X, (limCoord φ).dualNorm ≤ B := by
      refine ⟨(s N0).ambientNorm + 1, by
        have := Real.add_le_add (AmbientDualSpace.ambientNorm_nonneg (s N0)) Real.zero_lt_one.1
        rwa [Real.add_zero] at this, fun φ => ?_⟩
      apply Real.le_of_forall_pos_le_add; intro eps heps
      rcases hlimCoord φ eps heps with ⟨N1, hN1⟩
      let N := Nat.max N0 N1
      have h1 : (limCoord φ).dualNorm ≤ ((s N).coord φ).dualNorm +
          (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ))).dualNorm := by
        have heq : limCoord φ = DualALElem.add ((s N).coord φ)
            (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ)))) :=
          DualALElem.ext fun m => by
            change (limCoord φ).val m = ((s N).coord φ).val m + -(((s N).coord φ).val m + -(limCoord φ).val m)
            rw [Real.neg_add, Real.neg_neg, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
        have htri : (DualALElem.add ((s N).coord φ)
            (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ))))).dualNorm ≤
            ((s N).coord φ).dualNorm +
            (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ)))).dualNorm :=
          (dualALSpaceBL X φ).norm_add_le ((s N).coord φ)
            (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ))))
        have hneg : (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ)))).dualNorm =
            (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ))).dualNorm := by
          have h := (dualALSpaceBL X φ).norm_smul (-1) (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ)))
          rw [← (dualALSpaceBL X φ).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
              Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul] at h
          exact h
        rw [hneg] at htri
        have hstep : (limCoord φ).dualNorm =
            (DualALElem.add ((s N).coord φ) (DualALElem.neg (DualALElem.add ((s N).coord φ) (DualALElem.neg (limCoord φ))))).dualNorm :=
          congrArg DualALElem.dualNorm heq
        rw [hstep]; exact htri
      have h2 : ((s N).coord φ).dualNorm ≤ (s N0).ambientNorm + 1 := by
        have h3 := Real.le_trans (AmbientDualSpace.coord_norm_le (AmbientDualSpace.add (s N) (AmbientDualSpace.neg (s N0))) φ)
          (hN0 N N0 (Nat.le_max_left _ _) (Nat.le_refl N0))
        have heq : (s N).coord φ = DualALElem.add ((s N0).coord φ)
            (DualALElem.add ((s N).coord φ) (DualALElem.neg ((s N0).coord φ))) :=
          DualALElem.ext fun m => by
            change ((s N).coord φ).val m = ((s N0).coord φ).val m + (((s N).coord φ).val m + -((s N0).coord φ).val m)
            rw [Real.add_comm (((s N).coord φ).val m), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
        rw [heq]
        exact Real.le_trans ((dualALSpaceBL X φ).norm_add_le _ _)
          (Real.add_le_add (AmbientDualSpace.coord_norm_le (s N0) φ) h3)
      exact Real.le_trans h1 (Real.add_le_add h2 (hN1 N (Nat.le_max_right _ _)))
    let z : AmbientDualSpace X := ⟨limCoord, hbdd⟩
    refine ⟨z, fun eps heps => ?_⟩
    rcases hs eps heps with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    apply AmbientDualSpace.ambientNorm_le; intro φ
    apply Real.le_of_forall_pos_le_add; intro delta hdelta
    rcases hlimCoord φ delta hdelta with ⟨N1, hN1⟩
    let k := Nat.max N N1
    have hsplit : DualALElem.add ((s n).coord φ) (DualALElem.neg (limCoord φ)) =
        DualALElem.add (DualALElem.add ((s n).coord φ) (DualALElem.neg ((s k).coord φ)))
          (DualALElem.add ((s k).coord φ) (DualALElem.neg (limCoord φ))) :=
      DualALElem.ext fun m => by
        change ((s n).coord φ).val m + -(limCoord φ).val m =
          (((s n).coord φ).val m + -((s k).coord φ).val m) + (((s k).coord φ).val m + -(limCoord φ).val m)
        rw [Real.add_assoc (((s n).coord φ).val m), ← Real.add_assoc (-((s k).coord φ).val m), Real.add_left_neg, Real.zero_add]
    change (DualALElem.add ((s n).coord φ) (DualALElem.neg (limCoord φ))).dualNorm ≤ eps + delta
    rw [hsplit]
    exact Real.le_trans ((dualALSpaceBL X φ).norm_add_le _ _)
      (Real.add_le_add (Real.le_trans (AmbientDualSpace.coord_norm_le (AmbientDualSpace.add (s n) (AmbientDualSpace.neg (s k))) φ) (hN n k hn (Nat.le_max_left _ _)))
                       (hN1 k (Nat.le_max_right _ _)))

-- Canonical lattice isometry X ↪ Z = ambientBL X
def embedX (X : BanachLattice.{u}) : LatticeIsometry X (ambientBL X) where
  toFun x := {
    coord := fun φ => evalEmbed (φ := φ) x
    bounded := ⟨X.norm x, X.norm_nonneg x, fun φ => by
      rw [evalEmbed_norm]
      have h1 := φ.le_norm (X.abs_nonneg x)
      rwa [X.norm_abs] at h1⟩
  }
  map_add x y := AmbientDualSpace.ext fun φ => evalEmbed_add x y
  map_smul a x := AmbientDualSpace.ext fun φ => evalEmbed_smul a x
  map_sup x y := AmbientDualSpace.ext fun φ => evalEmbed_sup x y
  map_norm x := by
    apply Real.le_antisymm
    · apply AmbientDualSpace.ambientNorm_le; intro φ
      change (evalEmbed (φ := φ) x).dualNorm ≤ X.norm x
      rw [evalEmbed_norm]
      have h1 := φ.le_norm (X.abs_nonneg x)
      rwa [X.norm_abs] at h1
    · rcases exists_posNormFunc_eq_norm x with ⟨φ, hφ⟩
      have h1 := AmbientDualSpace.coord_norm_le
        ⟨fun ψ => evalEmbed (φ := ψ) x, ⟨X.norm x, X.norm_nonneg x, fun ψ => by
          rw [evalEmbed_norm]; have := ψ.le_norm (X.abs_nonneg x); rwa [X.norm_abs] at this⟩⟩ φ
      change (evalEmbed (φ := φ) x).dualNorm ≤ _ at h1
      rwa [evalEmbed_norm, hφ] at h1

-- The ambient space Z = (⊕_φ M_φ^*)_{ℓ_∞} is 1-injective!
theorem ambient_isInjective (X : BanachLattice.{u}) :
    IsInjective.{u, v} (ambientBL X) := by
  intro Y Y0 T0
  rw [Real.one_mul]
  have hcoord : ∀ φ : PosNormFunc X, ∃ Tφ : PositiveOp Y (dualALSpaceBL X φ),
      (∀ (y : Y.carrier) (hy : Y0.mem y), Tφ.toFun y = (T0.toFun ⟨y, hy⟩).coord φ) ∧
      Tφ.opNorm ≤ T0.opNorm := by
    intro φ
    let T0φ : PositiveOp Y0.toBanachLattice (dualALSpaceBL X φ) := {
      toFun := fun y0 => (T0.toFun y0).coord φ
      map_add := fun y1 y2 => by rw [T0.map_add]; rfl
      map_smul := fun a y0 => by rw [T0.map_smul]; rfl
      map_nonneg := fun hy => T0.map_nonneg hy φ
      bounded := ⟨T0.opNorm, T0.opNorm_nonneg, fun y0 =>
        Real.le_trans (AmbientDualSpace.coord_norm_le (T0.toFun y0) φ) (T0.norm_map_le y0)⟩
    }
    have hT0φ : T0φ.opNorm ≤ T0.opNorm :=
      PositiveOp.opNorm_le T0φ T0.opNorm_nonneg fun y0 =>
        Real.le_trans (AmbientDualSpace.coord_norm_le (T0.toFun y0) φ) (T0.norm_map_le y0)
    rcases dualAL_isInjective.{u, v} X φ Y Y0 T0φ with ⟨Tφ, hExt, hNorm⟩
    rw [Real.one_mul] at hNorm
    exact ⟨Tφ, hExt, Real.le_trans hNorm hT0φ⟩
  let Tφ_fn : (φ : PosNormFunc X) → PositiveOp Y (dualALSpaceBL X φ) := fun φ => Classical.choose (hcoord φ)
  have hTφ_spec : ∀ φ, (∀ (y : Y.carrier) (hy : Y0.mem y), (Tφ_fn φ).toFun y = (T0.toFun ⟨y, hy⟩).coord φ) ∧
      (Tφ_fn φ).opNorm ≤ T0.opNorm := fun φ => Classical.choose_spec (hcoord φ)
  let T : PositiveOp Y (ambientBL X) := {
    toFun := fun y => {
      coord := fun φ => (Tφ_fn φ).toFun y
      bounded := ⟨T0.opNorm * Y.norm y, Real.mul_nonneg T0.opNorm_nonneg (Y.norm_nonneg y), fun φ =>
        Real.le_trans ((Tφ_fn φ).norm_map_le y)
          (Real.mul_le_mul_of_nonneg_right (hTφ_spec φ).2 (Y.norm_nonneg y))⟩
    }
    map_add := fun y1 y2 => AmbientDualSpace.ext fun φ => (Tφ_fn φ).map_add y1 y2
    map_smul := fun a y => AmbientDualSpace.ext fun φ => (Tφ_fn φ).map_smul a y
    map_nonneg := fun hy φ => (Tφ_fn φ).map_nonneg hy
    bounded := ⟨T0.opNorm, T0.opNorm_nonneg, fun y => AmbientDualSpace.ambientNorm_le _ fun φ =>
      Real.le_trans ((Tφ_fn φ).norm_map_le y)
        (Real.mul_le_mul_of_nonneg_right (hTφ_spec φ).2 (Y.norm_nonneg y))⟩
  }
  refine ⟨T, fun y hy => AmbientDualSpace.ext fun φ => (hTφ_spec φ).1 y hy, ?_⟩
  exact PositiveOp.opNorm_le T T0.opNorm_nonneg fun y => AmbientDualSpace.ambientNorm_le _ fun φ =>
    Real.le_trans ((Tφ_fn φ).norm_map_le y)
      (Real.mul_le_mul_of_nonneg_right (hTφ_spec φ).2 (Y.norm_nonneg y))

-- Positive contractive endomorphisms of Z fixing embedX(X)
structure XMap (X : BanachLattice.{u}) where
  op : PositiveOp (ambientBL X) (ambientBL X)
  contractive : op.opNorm ≤ 1
  fixes_X : ∀ x : X.carrier, op.toFun ((embedX X).toFun x) = (embedX X).toFun x

def idXMap (X : BanachLattice.{u}) : XMap X where
  op := {
    toFun := id
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_nonneg := fun h => h
    bounded := ⟨1, Real.zero_lt_one.1, fun z => by rw [Real.one_mul]; exact Real.le_refl _⟩
  }
  contractive := PositiveOp.opNorm_le _ Real.zero_lt_one.1 fun z => by rw [Real.one_mul]; exact Real.le_refl _
  fixes_X _ := rfl

-- Preorder on XMap X: ψ1 ⪯_zorn ψ2 iff ‖ψ2 z‖ ≤ ‖ψ1 z‖ for all z ∈ Z
def xmapLE {X : BanachLattice.{u}} (ψ1 ψ2 : XMap X) : Prop :=
  ∀ z : AmbientDualSpace X, (ψ2.op.toFun z).ambientNorm ≤ (ψ1.op.toFun z).ambientNorm

-- Existence of a minimal X-map φ0 via Zorn's Lemma and coordinatewise ultrafilter limits!
theorem exists_minimal_XMap (X : BanachLattice.{u}) :
    ∃ φ0 : XMap X, ∀ ψ : XMap X, xmapLE φ0 ψ → xmapLE ψ φ0 := by
  have hrefl : ∀ ψ : XMap X, xmapLE ψ ψ := fun _ _ => Real.le_refl _
  have htrans : ∀ ψ1 ψ2 ψ3 : XMap X, xmapLE ψ1 ψ2 → xmapLE ψ2 ψ3 → xmapLE ψ1 ψ3 :=
    fun _ _ _ h1 h2 z => Real.le_trans (h2 z) (h1 z)
  have hchain : ∀ C : XMap X → Prop, IsChain xmapLE C → ∃ u : XMap X, IsUpperBound xmapLE C u := by
    intro C hC
    by_cases hne : ∃ ψ, C ψ
    · let I : Type u := {ψ : XMap X // C ψ}
      let F0 : Filter I := {
        sets := fun A => ∃ i0 : I, ∀ i : I, xmapLE i0.1 i.1 → A i
        univ_mem := let ⟨ψ, hψ⟩ := hne; ⟨⟨ψ, hψ⟩, fun _ _ => trivial⟩
        empty_not_mem := fun ⟨i0, hi0⟩ => hi0 i0 (hrefl i0.1)
        inter_mem := fun ⟨i1, h1⟩ ⟨i2, h2⟩ => by
          rcases hC i1.1 i2.1 i1.2 i2.2 with hle | hle
          · exact ⟨i2, fun i hi => ⟨h1 i (htrans _ _ _ hle hi), h2 i hi⟩⟩
          · exact ⟨i1, fun i hi => ⟨h1 i hi, h2 i (htrans _ _ _ hle hi)⟩⟩
        upward := fun hsub ⟨i0, hi0⟩ => ⟨i0, fun i hi => hsub i (hi0 i hi)⟩
      }
      rcases ultrafilter_extends F0 with ⟨U, hUF, hU⟩
      have hbound : ∀ (z : AmbientDualSpace X) (φ : PosNormFunc X) (m : AMSpaceElem X φ) (i : I),
          -(z.ambientNorm * m.amNorm) ≤ ((i.1.op.toFun z).coord φ).val m ∧
          ((i.1.op.toFun z).coord φ).val m ≤ z.ambientNorm * m.amNorm := by
        intro z φ m i
        rw [← Real.abs_le]
        calc Real.abs (((i.1.op.toFun z).coord φ).val m)
            ≤ ((i.1.op.toFun z).coord φ).dualNorm * m.amNorm := DualALElem.abs_val_le_dualNorm _ m
          _ ≤ (i.1.op.toFun z).ambientNorm * m.amNorm :=
              Real.mul_le_mul_of_nonneg_right (AmbientDualSpace.coord_norm_le _ φ) (AMSpaceElem.amNorm_nonneg m)
          _ ≤ (i.1.op.opNorm * z.ambientNorm) * m.amNorm :=
              Real.mul_le_mul_of_nonneg_right (i.1.op.norm_map_le z) (AMSpaceElem.amNorm_nonneg m)
          _ ≤ (1 * z.ambientNorm) * m.amNorm :=
              Real.mul_le_mul_of_nonneg_right
                (Real.mul_le_mul_of_nonneg_right i.1.contractive (AmbientDualSpace.ambientNorm_nonneg z))
                (AMSpaceElem.amNorm_nonneg m)
          _ = z.ambientNorm * m.amNorm := by rw [Real.one_mul]
      let limVal : AmbientDualSpace X → (φ : PosNormFunc X) → AMSpaceElem X φ → Real :=
        fun z φ m => ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m)
          (-(z.ambientNorm * m.amNorm)) (z.ambientNorm * m.amNorm)
          (fun i => (hbound z φ m i).1) (fun i => (hbound z φ m i).2)
      -- Upper bound property on every coordinate and every i0 ∈ C
      have hlim_le_i0 : ∀ (i0 : I) (z : AmbientDualSpace X) (φ : PosNormFunc X) (m : AMSpaceElem X φ),
          m.amNorm ≤ 1 → Real.abs (limVal z φ m) ≤ (i0.1.op.toFun z).ambientNorm := by
        intro i0 z φ m hm
        rw [Real.abs_le]
        have htail : U.sets (fun i : I => xmapLE i0.1 i.1) := hUF _ ⟨i0, fun _ h => h⟩
        constructor
        · apply ulim_ge_of_mem
          refine U.upward (fun i hi => ?_) htail
          have h1 : Real.abs (((i.1.op.toFun z).coord φ).val m) ≤ (i0.1.op.toFun z).ambientNorm :=
            Real.le_trans (DualALElem.abs_val_le_dualNorm_of_norm_le_one _ hm)
              (Real.le_trans (AmbientDualSpace.coord_norm_le _ φ) (hi z))
          exact (Real.abs_le.mp h1).1
        · apply ulim_le_of_mem
          refine U.upward (fun i hi => ?_) htail
          have h1 : Real.abs (((i.1.op.toFun z).coord φ).val m) ≤ (i0.1.op.toFun z).ambientNorm :=
            Real.le_trans (DualALElem.abs_val_le_dualNorm_of_norm_le_one _ hm)
              (Real.le_trans (AmbientDualSpace.coord_norm_le _ φ) (hi z))
          exact (Real.abs_le.mp h1).2
      let uCoord : AmbientDualSpace X → (φ : PosNormFunc X) → DualALElem X φ := fun z φ => {
        val := fun m => limVal z φ m
        map_add := fun m1 m2 => by
          dsimp only [limVal]
          have hbound12 : ∀ i : I,
              -((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm)) ≤
                ((i.1.op.toFun z).coord φ).val m1 + ((i.1.op.toFun z).coord φ).val m2 ∧
              ((i.1.op.toFun z).coord φ).val m1 + ((i.1.op.toFun z).coord φ).val m2 ≤
                (z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm) := fun i =>
            ⟨by rw [Real.neg_add]; exact Real.add_le_add (hbound z φ m1 i).1 (hbound z φ m2 i).1,
             Real.add_le_add (hbound z φ m1 i).2 (hbound z φ m2 i).2⟩
          have h : ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m1 + ((i.1.op.toFun z).coord φ).val m2)
              (-((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm)))
              ((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) =
              ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m1)
                (-(z.ambientNorm * m1.amNorm)) (z.ambientNorm * m1.amNorm)
                (fun i => (hbound z φ m1 i).1) (fun i => (hbound z φ m1 i).2) +
              ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m2)
                (-(z.ambientNorm * m2.amNorm)) (z.ambientNorm * m2.amNorm)
                (fun i => (hbound z φ m2 i).1) (fun i => (hbound z φ m2 i).2) :=
            ulim_add
          have hle1 : ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val (AMSpaceElem.add m1 m2))
              (-(z.ambientNorm * (AMSpaceElem.add m1 m2).amNorm)) (z.ambientNorm * (AMSpaceElem.add m1 m2).amNorm)
              (fun i => (hbound z φ (AMSpaceElem.add m1 m2) i).1) (fun i => (hbound z φ (AMSpaceElem.add m1 m2) i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m1 + ((i.1.op.toFun z).coord φ).val m2)
              (-((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm)))
              ((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) :=
            ulim_le_ulim fun i => by rw [((i.1.op.toFun z).coord φ).map_add]; exact Real.le_refl _
          have hle2 : ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m1 + ((i.1.op.toFun z).coord φ).val m2)
              (-((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm)))
              ((z.ambientNorm * m1.amNorm) + (z.ambientNorm * m2.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val (AMSpaceElem.add m1 m2))
              (-(z.ambientNorm * (AMSpaceElem.add m1 m2).amNorm)) (z.ambientNorm * (AMSpaceElem.add m1 m2).amNorm)
              (fun i => (hbound z φ (AMSpaceElem.add m1 m2) i).1) (fun i => (hbound z φ (AMSpaceElem.add m1 m2) i).2) :=
            ulim_le_ulim fun i => by rw [((i.1.op.toFun z).coord φ).map_add]; exact Real.le_refl _
          exact (Real.le_antisymm hle1 hle2).trans h
        map_smul := fun a m => by
          dsimp only [limVal]
          have hbounda : ∀ i : I,
              -(Real.abs a * (z.ambientNorm * m.amNorm)) ≤ a * ((i.1.op.toFun z).coord φ).val m ∧
              a * ((i.1.op.toFun z).coord φ).val m ≤ Real.abs a * (z.ambientNorm * m.amNorm) := fun i => by
            rw [← Real.abs_le, Real.abs_mul]
            exact Real.mul_le_mul_of_nonneg_left (Real.abs_le.mpr (hbound z φ m i)) (Real.abs_nonneg a)
          have h : ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) =
              a * ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m)
                (-(z.ambientNorm * m.amNorm)) (z.ambientNorm * m.amNorm)
                (fun i => (hbound z φ m i).1) (fun i => (hbound z φ m i).2) :=
            ulim_smul a
          have hle1 : ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val (AMSpaceElem.smul a m))
              (-(z.ambientNorm * (AMSpaceElem.smul a m).amNorm)) (z.ambientNorm * (AMSpaceElem.smul a m).amNorm)
              (fun i => (hbound z φ (AMSpaceElem.smul a m) i).1) (fun i => (hbound z φ (AMSpaceElem.smul a m) i).2) ≤
              ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) :=
            ulim_le_ulim fun i => by rw [((i.1.op.toFun z).coord φ).map_smul]; exact Real.le_refl _
          have hle2 : ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val (AMSpaceElem.smul a m))
              (-(z.ambientNorm * (AMSpaceElem.smul a m).amNorm)) (z.ambientNorm * (AMSpaceElem.smul a m).amNorm)
              (fun i => (hbound z φ (AMSpaceElem.smul a m) i).1) (fun i => (hbound z φ (AMSpaceElem.smul a m) i).2) :=
            ulim_le_ulim fun i => by rw [((i.1.op.toFun z).coord φ).map_smul]; exact Real.le_refl _
          exact (Real.le_antisymm hle1 hle2).trans h
        bounded := ⟨z.ambientNorm, AmbientDualSpace.ambientNorm_nonneg z, fun m => by
          rw [Real.abs_le]
          exact ⟨ulim_ge_of_mem (U.upward (fun i _ => (hbound z φ m i).1) U.univ_mem),
                 ulim_le_of_mem (U.upward (fun i _ => (hbound z φ m i).2) U.univ_mem)⟩⟩
      }
      let uOp : PositiveOp (ambientBL X) (ambientBL X) := {
        toFun := fun z => {
          coord := uCoord z
          bounded := ⟨z.ambientNorm, AmbientDualSpace.ambientNorm_nonneg z, fun φ =>
            DualALElem.dualNorm_le_of_bound (uCoord z φ) (AmbientDualSpace.ambientNorm_nonneg z) fun m hm => by
              rcases hne with ⟨ψ0, hψ0⟩
              have h1 := hlim_le_i0 ⟨ψ0, hψ0⟩ z φ m hm
              have h2 : (ψ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
                have := Real.le_trans (ψ0.op.norm_map_le z)
                  (Real.mul_le_mul_of_nonneg_right ψ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
                rwa [Real.one_mul] at this
              exact Real.le_trans h1 h2⟩
        }
        map_add := fun z1 z2 => AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
          change limVal (AmbientDualSpace.add z1 z2) φ m = limVal z1 φ m + limVal z2 φ m
          dsimp only [limVal]
          have hbound12 : ∀ i : I,
              -((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm)) ≤
                ((i.1.op.toFun z1).coord φ).val m + ((i.1.op.toFun z2).coord φ).val m ∧
              ((i.1.op.toFun z1).coord φ).val m + ((i.1.op.toFun z2).coord φ).val m ≤
                (z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm) := fun i =>
            ⟨by rw [Real.neg_add]; exact Real.add_le_add (hbound z1 φ m i).1 (hbound z2 φ m i).1,
             Real.add_le_add (hbound z1 φ m i).2 (hbound z2 φ m i).2⟩
          have h : ulim U hU (fun i : I => ((i.1.op.toFun z1).coord φ).val m + ((i.1.op.toFun z2).coord φ).val m)
              (-((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm)))
              ((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) =
              ulim U hU (fun i : I => ((i.1.op.toFun z1).coord φ).val m)
                (-(z1.ambientNorm * m.amNorm)) (z1.ambientNorm * m.amNorm)
                (fun i => (hbound z1 φ m i).1) (fun i => (hbound z1 φ m i).2) +
              ulim U hU (fun i : I => ((i.1.op.toFun z2).coord φ).val m)
                (-(z2.ambientNorm * m.amNorm)) (z2.ambientNorm * m.amNorm)
                (fun i => (hbound z2 φ m i).1) (fun i => (hbound z2 φ m i).2) :=
            ulim_add
          have hle1 : ulim U hU (fun i : I => ((i.1.op.toFun (AmbientDualSpace.add z1 z2)).coord φ).val m)
              (-((AmbientDualSpace.add z1 z2).ambientNorm * m.amNorm)) ((AmbientDualSpace.add z1 z2).ambientNorm * m.amNorm)
              (fun i => (hbound (AmbientDualSpace.add z1 z2) φ m i).1) (fun i => (hbound (AmbientDualSpace.add z1 z2) φ m i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun z1).coord φ).val m + ((i.1.op.toFun z2).coord φ).val m)
              (-((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm)))
              ((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) :=
            ulim_le_ulim fun i => by rw [i.1.op.map_add]; exact Real.le_refl _
          have hle2 : ulim U hU (fun i : I => ((i.1.op.toFun z1).coord φ).val m + ((i.1.op.toFun z2).coord φ).val m)
              (-((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm)))
              ((z1.ambientNorm * m.amNorm) + (z2.ambientNorm * m.amNorm))
              (fun i => (hbound12 i).1) (fun i => (hbound12 i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun (AmbientDualSpace.add z1 z2)).coord φ).val m)
              (-((AmbientDualSpace.add z1 z2).ambientNorm * m.amNorm)) ((AmbientDualSpace.add z1 z2).ambientNorm * m.amNorm)
              (fun i => (hbound (AmbientDualSpace.add z1 z2) φ m i).1) (fun i => (hbound (AmbientDualSpace.add z1 z2) φ m i).2) :=
            ulim_le_ulim fun i => by rw [i.1.op.map_add]; exact Real.le_refl _
          exact (Real.le_antisymm hle1 hle2).trans h
        map_smul := fun a z => AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
          change limVal (AmbientDualSpace.smul a z) φ m = a * limVal z φ m
          dsimp only [limVal]
          have hbounda : ∀ i : I,
              -(Real.abs a * (z.ambientNorm * m.amNorm)) ≤ a * ((i.1.op.toFun z).coord φ).val m ∧
              a * ((i.1.op.toFun z).coord φ).val m ≤ Real.abs a * (z.ambientNorm * m.amNorm) := fun i => by
            rw [← Real.abs_le, Real.abs_mul]
            exact Real.mul_le_mul_of_nonneg_left (Real.abs_le.mpr (hbound z φ m i)) (Real.abs_nonneg a)
          have h : ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) =
              a * ulim U hU (fun i : I => ((i.1.op.toFun z).coord φ).val m)
                (-(z.ambientNorm * m.amNorm)) (z.ambientNorm * m.amNorm)
                (fun i => (hbound z φ m i).1) (fun i => (hbound z φ m i).2) :=
            ulim_smul a
          have hle1 : ulim U hU (fun i : I => ((i.1.op.toFun (AmbientDualSpace.smul a z)).coord φ).val m)
              (-((AmbientDualSpace.smul a z).ambientNorm * m.amNorm)) ((AmbientDualSpace.smul a z).ambientNorm * m.amNorm)
              (fun i => (hbound (AmbientDualSpace.smul a z) φ m i).1) (fun i => (hbound (AmbientDualSpace.smul a z) φ m i).2) ≤
              ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) :=
            ulim_le_ulim fun i => by rw [i.1.op.map_smul]; exact Real.le_refl _
          have hle2 : ulim U hU (fun i : I => a * ((i.1.op.toFun z).coord φ).val m)
              (-(Real.abs a * (z.ambientNorm * m.amNorm))) (Real.abs a * (z.ambientNorm * m.amNorm))
              (fun i => (hbounda i).1) (fun i => (hbounda i).2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun (AmbientDualSpace.smul a z)).coord φ).val m)
              (-((AmbientDualSpace.smul a z).ambientNorm * m.amNorm)) ((AmbientDualSpace.smul a z).ambientNorm * m.amNorm)
              (fun i => (hbound (AmbientDualSpace.smul a z) φ m i).1) (fun i => (hbound (AmbientDualSpace.smul a z) φ m i).2) :=
            ulim_le_ulim fun i => by rw [i.1.op.map_smul]; exact Real.le_refl _
          exact (Real.le_antisymm hle1 hle2).trans h
        map_nonneg := fun {z} hz φ m hm => by
          change 0 ≤ limVal z φ m
          apply ulim_ge_of_mem
          exact U.upward (fun i _ => i.1.op.map_nonneg hz φ m hm) U.univ_mem
        bounded := ⟨1, Real.zero_lt_one.1, fun z => by
          have hle : (AmbientDualSpace.ambientNorm ⟨uCoord z, ⟨z.ambientNorm, AmbientDualSpace.ambientNorm_nonneg z, fun φ =>
              DualALElem.dualNorm_le_of_bound (uCoord z φ) (AmbientDualSpace.ambientNorm_nonneg z) fun m hm => by
                rcases hne with ⟨ψ0, hψ0⟩
                have h1 := hlim_le_i0 ⟨ψ0, hψ0⟩ z φ m hm
                have h2 : (ψ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
                  have := Real.le_trans (ψ0.op.norm_map_le z)
                    (Real.mul_le_mul_of_nonneg_right ψ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
                  rwa [Real.one_mul] at this
                exact Real.le_trans h1 h2⟩⟩) ≤ z.ambientNorm := by
            apply AmbientDualSpace.ambientNorm_le; intro φ
            apply DualALElem.dualNorm_le_of_bound (uCoord z φ) (AmbientDualSpace.ambientNorm_nonneg z); intro m hm
            rcases hne with ⟨ψ0, hψ0⟩
            have h1 := hlim_le_i0 ⟨ψ0, hψ0⟩ z φ m hm
            have h2 : (ψ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
              have := Real.le_trans (ψ0.op.norm_map_le z)
                (Real.mul_le_mul_of_nonneg_right ψ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
              rwa [Real.one_mul] at this
            exact Real.le_trans h1 h2
          exact Real.le_trans hle (by rw [Real.one_mul]; exact Real.le_refl _)⟩
      }
      let u : XMap X := {
        op := uOp
        contractive := PositiveOp.opNorm_le uOp Real.zero_lt_one.1 fun z => by
          rw [Real.one_mul]
          apply AmbientDualSpace.ambientNorm_le; intro φ
          apply DualALElem.dualNorm_le_of_bound (uCoord z φ) (AmbientDualSpace.ambientNorm_nonneg z); intro m hm
          rcases hne with ⟨ψ0, hψ0⟩
          have h1 := hlim_le_i0 ⟨ψ0, hψ0⟩ z φ m hm
          have h2 : (ψ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
            have := Real.le_trans (ψ0.op.norm_map_le z)
              (Real.mul_le_mul_of_nonneg_right ψ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
            rwa [Real.one_mul] at this
          exact Real.le_trans h1 h2
        fixes_X := fun x => AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
          change limVal ((embedX X).toFun x) φ m = (((embedX X).toFun x).coord φ).val m
          dsimp only [limVal]
          have hcx : -(((embedX X).toFun x).ambientNorm * m.amNorm) ≤ (((embedX X).toFun x).coord φ).val m ∧
              (((embedX X).toFun x).coord φ).val m ≤ ((embedX X).toFun x).ambientNorm * m.amNorm := by
            rw [← Real.abs_le]
            exact Real.le_trans (DualALElem.abs_val_le_dualNorm _ m)
              (Real.mul_le_mul_of_nonneg_right (AmbientDualSpace.coord_norm_le _ φ) (AMSpaceElem.amNorm_nonneg m))
          have hconst : ulim U hU (fun _ : I => (((embedX X).toFun x).coord φ).val m)
              (-(((embedX X).toFun x).ambientNorm * m.amNorm)) (((embedX X).toFun x).ambientNorm * m.amNorm)
              (fun _ => hcx.1) (fun _ => hcx.2) = (((embedX X).toFun x).coord φ).val m :=
            ulim_const _ _ _ (fun _ => hcx.1) (fun _ => hcx.2)
          have hle1 : ulim U hU (fun i : I => ((i.1.op.toFun ((embedX X).toFun x)).coord φ).val m)
              (-(((embedX X).toFun x).ambientNorm * m.amNorm)) (((embedX X).toFun x).ambientNorm * m.amNorm)
              (fun i => (hbound ((embedX X).toFun x) φ m i).1) (fun i => (hbound ((embedX X).toFun x) φ m i).2) ≤
              ulim U hU (fun _ : I => (((embedX X).toFun x).coord φ).val m)
              (-(((embedX X).toFun x).ambientNorm * m.amNorm)) (((embedX X).toFun x).ambientNorm * m.amNorm)
              (fun _ => hcx.1) (fun _ => hcx.2) :=
            ulim_le_ulim fun i => by rw [i.1.fixes_X x]; exact Real.le_refl _
          have hle2 : ulim U hU (fun _ : I => (((embedX X).toFun x).coord φ).val m)
              (-(((embedX X).toFun x).ambientNorm * m.amNorm)) (((embedX X).toFun x).ambientNorm * m.amNorm)
              (fun _ => hcx.1) (fun _ => hcx.2) ≤
              ulim U hU (fun i : I => ((i.1.op.toFun ((embedX X).toFun x)).coord φ).val m)
              (-(((embedX X).toFun x).ambientNorm * m.amNorm)) (((embedX X).toFun x).ambientNorm * m.amNorm)
              (fun i => (hbound ((embedX X).toFun x) φ m i).1) (fun i => (hbound ((embedX X).toFun x) φ m i).2) :=
            ulim_le_ulim fun i => by rw [i.1.fixes_X x]; exact Real.le_refl _
          exact (Real.le_antisymm hle1 hle2).trans hconst
      }
      refine ⟨u, fun ψ hψ z => AmbientDualSpace.ambientNorm_le _ fun φ =>
        DualALElem.dualNorm_le_of_bound (uCoord z φ) (AmbientDualSpace.ambientNorm_nonneg _) fun m hm =>
          hlim_le_i0 ⟨ψ, hψ⟩ z φ m hm⟩
    · exact ⟨idXMap X, fun ψ hψ => absurd ⟨ψ, hψ⟩ hne⟩
  exact zorn_preorder (r := xmapLE) hrefl htrans hchain

-- Iterates φ0^{n+1} and Cesàro averages prove idempotence φ0 ∘ φ0 = φ0
def iterOp {X : BanachLattice.{u}} (φ0 : XMap X) : Nat → AmbientDualSpace X → AmbientDualSpace X
  | 0, z => φ0.op.toFun z
  | n + 1, z => φ0.op.toFun (iterOp φ0 n z)

def cesaroSum {X : BanachLattice.{u}} (φ0 : XMap X) : Nat → AmbientDualSpace X → AmbientDualSpace X
  | 0, z => φ0.op.toFun z
  | n + 1, z => AmbientDualSpace.add (cesaroSum φ0 n z) (iterOp φ0 (n + 1) z)

theorem minimal_XMap_idempotent {X : BanachLattice.{u}} (φ0 : XMap X)
    (hmin : ∀ ψ : XMap X, xmapLE φ0 ψ → xmapLE ψ φ0) :
    ∀ z : AmbientDualSpace X, φ0.op.toFun (φ0.op.toFun z) = φ0.op.toFun z := by
  have hiter_add : ∀ n z1 z2, iterOp φ0 n (AmbientDualSpace.add z1 z2) =
      AmbientDualSpace.add (iterOp φ0 n z1) (iterOp φ0 n z2) := by
    intro n; induction n with
    | zero => exact φ0.op.map_add
    | succ k ih => intro z1 z2; change φ0.op.toFun (iterOp φ0 k _) = _; rw [ih, φ0.op.map_add]; rfl
  have hiter_smul : ∀ n a z, iterOp φ0 n (AmbientDualSpace.smul a z) =
      AmbientDualSpace.smul a (iterOp φ0 n z) := by
    intro n; induction n with
    | zero => exact φ0.op.map_smul
    | succ k ih => intro a z; change φ0.op.toFun (iterOp φ0 k _) = _; rw [ih, φ0.op.map_smul]; rfl
  have hiter_nonneg : ∀ n {z}, AmbientDualSpace.le AmbientDualSpace.zero z →
      AmbientDualSpace.le AmbientDualSpace.zero (iterOp φ0 n z) := by
    intro n; induction n with
    | zero => intro z hz; exact φ0.op.map_nonneg hz
    | succ k ih => intro z hz; exact φ0.op.map_nonneg (ih hz)
  have hiter_fixes : ∀ n x, iterOp φ0 n ((embedX X).toFun x) = (embedX X).toFun x := by
    intro n; induction n with
    | zero => exact φ0.fixes_X
    | succ k ih => intro x; change φ0.op.toFun (iterOp φ0 k _) = _; rw [ih, φ0.fixes_X]
  have hiter_norm : ∀ n z, (iterOp φ0 n z).ambientNorm ≤ (φ0.op.toFun z).ambientNorm := by
    intro n; induction n with
    | zero => intro z; exact Real.le_refl _
    | succ k ih =>
      intro z
      have h1 := φ0.op.norm_map_le (iterOp φ0 k z)
      have h2 : φ0.op.opNorm * (iterOp φ0 k z).ambientNorm ≤ (iterOp φ0 k z).ambientNorm := by
        have := Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg (iterOp φ0 k z))
        rwa [Real.one_mul] at this
      exact Real.le_trans h1 (Real.le_trans h2 (ih z))
  have hsum_add : ∀ n z1 z2, cesaroSum φ0 n (AmbientDualSpace.add z1 z2) =
      AmbientDualSpace.add (cesaroSum φ0 n z1) (cesaroSum φ0 n z2) := by
    intro n; induction n with
    | zero => exact φ0.op.map_add
    | succ k ih =>
      intro z1 z2
      change AmbientDualSpace.add (cesaroSum φ0 k _) (iterOp φ0 (k + 1) _) = _
      rw [ih, hiter_add]
      let Z := ambientBL X
      let a := cesaroSum φ0 k z1; let b := cesaroSum φ0 k z2
      let c := iterOp φ0 (k + 1) z1; let d := iterOp φ0 (k + 1) z2
      change Z.add (Z.add a b) (Z.add c d) = Z.add (Z.add a c) (Z.add b d)
      calc Z.add (Z.add a b) (Z.add c d) = Z.add a (Z.add b (Z.add c d)) := Z.add_assoc _ _ _
        _ = Z.add a (Z.add c (Z.add b d)) := by congr 1; rw [← Z.add_assoc b c d, Z.add_comm b c, Z.add_assoc c b d]
        _ = Z.add (Z.add a c) (Z.add b d) := (Z.add_assoc _ _ _).symm
  have hsum_smul : ∀ n a z, cesaroSum φ0 n (AmbientDualSpace.smul a z) =
      AmbientDualSpace.smul a (cesaroSum φ0 n z) := by
    intro n; induction n with
    | zero => exact φ0.op.map_smul
    | succ k ih =>
      intro a z
      change AmbientDualSpace.add (cesaroSum φ0 k _) (iterOp φ0 (k + 1) _) = _
      rw [ih, hiter_smul]; exact ((ambientBL X).smul_add a _ _).symm
  have hsum_nonneg : ∀ n {z}, AmbientDualSpace.le AmbientDualSpace.zero z →
      AmbientDualSpace.le AmbientDualSpace.zero (cesaroSum φ0 n z) := by
    intro n; induction n with
    | zero => intro z hz; exact φ0.op.map_nonneg hz
    | succ k ih =>
      intro z hz
      have := (ambientBL X).add_le_add (ih hz) (hiter_nonneg (k + 1) hz)
      rwa [(ambientBL X).zero_add] at this
  have hsum_fixes : ∀ n x, cesaroSum φ0 n ((embedX X).toFun x) =
      AmbientDualSpace.smul (Real.ofNat (n + 1)) ((embedX X).toFun x) := by
    intro n; induction n with
    | zero =>
      intro x; change φ0.op.toFun ((embedX X).toFun x) = (ambientBL X).smul 1 ((embedX X).toFun x)
      rw [φ0.fixes_X, (ambientBL X).one_smul]
    | succ k ih =>
      intro x
      change (ambientBL X).add (cesaroSum φ0 k ((embedX X).toFun x)) (iterOp φ0 (k + 1) ((embedX X).toFun x)) =
        (ambientBL X).smul (Real.ofNat (k + 2)) ((embedX X).toFun x)
      rw [ih, hiter_fixes, Real.ofNat_succ (k + 1), (ambientBL X).add_smul, (ambientBL X).one_smul]
  have hsum_norm : ∀ n z, (cesaroSum φ0 n z).ambientNorm ≤ Real.ofNat (n + 1) * (φ0.op.toFun z).ambientNorm := by
    intro n; induction n with
    | zero =>
      intro z; change (φ0.op.toFun z).ambientNorm ≤ 1 * (φ0.op.toFun z).ambientNorm
      rw [Real.one_mul]; exact Real.le_refl _
    | succ k ih =>
      intro z
      rw [Real.ofNat_succ (k + 1), Real.right_distrib, Real.one_mul]
      exact Real.le_trans ((ambientBL X).norm_add_le _ _) (Real.add_le_add (ih z) (hiter_norm (k + 1) z))
  -- Telescoping identity: cesaroSum n (z - φ0 z) = φ0 z - iterOp (n+1) z
  have htele : ∀ n z, cesaroSum φ0 n (AmbientDualSpace.add z (AmbientDualSpace.neg (φ0.op.toFun z))) =
      AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z)) := by
    intro n; induction n with
    | zero =>
      intro z; change φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (φ0.op.toFun z))) = _
      rw [φ0.op.map_add, φ0.op.map_neg]; rfl
    | succ k ih =>
      intro z
      change AmbientDualSpace.add (cesaroSum φ0 k _) (iterOp φ0 (k + 1) (AmbientDualSpace.add z (AmbientDualSpace.neg (φ0.op.toFun z)))) = _
      rw [ih, hiter_add]
      have hneg_iter : iterOp φ0 (k + 1) (AmbientDualSpace.neg (φ0.op.toFun z)) =
          AmbientDualSpace.neg (iterOp φ0 (k + 2) z) := by
        have h1 : AmbientDualSpace.neg (φ0.op.toFun z) = AmbientDualSpace.smul (-1) (φ0.op.toFun z) :=
          (ambientBL X).toRealVecSpace.neg_eq_neg_one_smul _
        rw [h1, hiter_smul]
        have h2 : AmbientDualSpace.smul (-1) (iterOp φ0 (k + 1) (φ0.op.toFun z)) =
            AmbientDualSpace.neg (iterOp φ0 (k + 1) (φ0.op.toFun z)) :=
          ((ambientBL X).toRealVecSpace.neg_eq_neg_one_smul _).symm
        rw [h2]
        have hshift : ∀ m w, iterOp φ0 m (φ0.op.toFun w) = iterOp φ0 (m + 1) w := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ j ihj => intro w; change φ0.op.toFun (iterOp φ0 j (φ0.op.toFun w)) = _; rw [ihj]; rfl
        rw [hshift (k + 1) z]
      rw [hneg_iter]
      exact AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
        change (((φ0.op.toFun z).coord φ).val m + -((iterOp φ0 (k + 1) z).coord φ).val m) +
            (((iterOp φ0 (k + 1) z).coord φ).val m + -((iterOp φ0 (k + 2) z).coord φ).val m) =
          ((φ0.op.toFun z).coord φ).val m + -((iterOp φ0 (k + 2) z).coord φ).val m
        rw [Real.add_assoc (((φ0.op.toFun z).coord φ).val m),
            ← Real.add_assoc (-((iterOp φ0 (k + 1) z).coord φ).val m), Real.add_left_neg, Real.zero_add]
  intro z
  have hdiff0 : (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (φ0.op.toFun (φ0.op.toFun z)))).ambientNorm = 0 := by
    apply Real.le_antisymm _ (AmbientDualSpace.ambientNorm_nonneg _)
    apply Real.le_of_forall_pos_le_add; intro eps heps
    rw [Real.zero_add]
    rcases Real.exists_nat_gt ((z.ambientNorm + z.ambientNorm) * Real.inv eps) with ⟨n, hn⟩
    have hn1_pos : (0 : Real) < Real.ofNat (n + 1) := by
      have h0 : ∀ m : Nat, (0 : Real) ≤ Real.ofNat m := by
        intro m; induction m with
        | zero => exact Real.le_refl 0
        | succ k ihk =>
          rw [Real.ofNat_succ]
          have := Real.add_le_add ihk Real.zero_lt_one.1; rwa [Real.add_zero] at this
      rw [Real.ofNat_succ]
      have h1 : (1 : Real) ≤ Real.ofNat n + 1 := by
        have := Real.add_le_add_right (h0 n) 1; rwa [Real.zero_add] at this
      exact Real.lt_of_lt_of_le Real.zero_lt_one h1
    let c := Real.inv (Real.ofNat (n + 1))
    have hc_pos : 0 < c := Real.inv_pos hn1_pos
    let ψn : XMap X := {
      op := {
        toFun := fun w => AmbientDualSpace.smul c (cesaroSum φ0 n w)
        map_add := fun w1 w2 => by rw [hsum_add]; exact (ambientBL X).smul_add c _ _
        map_smul := fun a w => by
          rw [hsum_smul]
          exact AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
            change c * (a * ((cesaroSum φ0 n w).coord φ).val m) = a * (c * ((cesaroSum φ0 n w).coord φ).val m)
            rw [← Real.mul_assoc, Real.mul_comm c a, Real.mul_assoc]
        map_nonneg := fun hw => (ambientBL X).smul_nonneg hc_pos.1 (hsum_nonneg n hw)
        bounded := ⟨1, Real.zero_lt_one.1, fun w => by
          rw [Real.one_mul]
          change (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm ≤ w.ambientNorm
          have h1 : (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm =
              Real.abs c * (cesaroSum φ0 n w).ambientNorm := (ambientBL X).norm_smul c _
          rw [h1, Real.abs_of_nonneg hc_pos.1]
          have h2 := Real.mul_le_mul_of_nonneg_left (hsum_norm n w) hc_pos.1
          have hinv : c * Real.ofNat (n + 1) = 1 := by
            dsimp only [c]; rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hn1_pos.2)]
          rw [← Real.mul_assoc, hinv, Real.one_mul] at h2
          have h3 : (φ0.op.toFun w).ambientNorm ≤ w.ambientNorm := by
            have := Real.le_trans (φ0.op.norm_map_le w)
              (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg w))
            rwa [Real.one_mul] at this
          exact Real.le_trans h2 h3⟩
      }
      contractive := PositiveOp.opNorm_le _ Real.zero_lt_one.1 fun w => by
        rw [Real.one_mul]
        change (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm ≤ w.ambientNorm
        have h1 : (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm =
            Real.abs c * (cesaroSum φ0 n w).ambientNorm := (ambientBL X).norm_smul c _
        rw [h1, Real.abs_of_nonneg hc_pos.1]
        have h2 := Real.mul_le_mul_of_nonneg_left (hsum_norm n w) hc_pos.1
        have hinv : c * Real.ofNat (n + 1) = 1 := by
          dsimp only [c]; rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hn1_pos.2)]
        rw [← Real.mul_assoc, hinv, Real.one_mul] at h2
        have h3 : (φ0.op.toFun w).ambientNorm ≤ w.ambientNorm := by
          have := Real.le_trans (φ0.op.norm_map_le w)
            (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg w))
          rwa [Real.one_mul] at this
        exact Real.le_trans h2 h3
      fixes_X := fun x => by
        change AmbientDualSpace.smul c (cesaroSum φ0 n ((embedX X).toFun x)) = (embedX X).toFun x
        rw [hsum_fixes n x]
        have hinv : c * Real.ofNat (n + 1) = 1 := by
          dsimp only [c]; rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hn1_pos.2)]
        change (ambientBL X).smul c ((ambientBL X).smul (Real.ofNat (n + 1)) ((embedX X).toFun x)) = _
        rw [← (ambientBL X).mul_smul, hinv, (ambientBL X).one_smul]
    }
    have hle_φ0 : xmapLE φ0 ψn := fun w => by
      change (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm ≤ (φ0.op.toFun w).ambientNorm
      have h1 : (AmbientDualSpace.smul c (cesaroSum φ0 n w)).ambientNorm =
          Real.abs c * (cesaroSum φ0 n w).ambientNorm := (ambientBL X).norm_smul c _
      rw [h1, Real.abs_of_nonneg hc_pos.1]
      have h2 := Real.mul_le_mul_of_nonneg_left (hsum_norm n w) hc_pos.1
      have hinv : c * Real.ofNat (n + 1) = 1 := by
        dsimp only [c]; rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hn1_pos.2)]
      rwa [← Real.mul_assoc, hinv, Real.one_mul] at h2
    have hge := hmin ψn hle_φ0 (AmbientDualSpace.add z (AmbientDualSpace.neg (φ0.op.toFun z)))
    rw [φ0.op.map_add, φ0.op.map_neg] at hge
    change (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (φ0.op.toFun (φ0.op.toFun z)))).ambientNorm ≤
      (AmbientDualSpace.smul c (cesaroSum φ0 n (AmbientDualSpace.add z (AmbientDualSpace.neg (φ0.op.toFun z))))).ambientNorm at hge
    rw [htele n z] at hge
    have hsm : (AmbientDualSpace.smul c (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z)))).ambientNorm =
        c * (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z))).ambientNorm := by
      have h1 := (ambientBL X).norm_smul c (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z)))
      rwa [Real.abs_of_nonneg hc_pos.1] at h1
    rw [hsm] at hge
    have hφz : (φ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
      have := Real.le_trans (φ0.op.norm_map_le z)
        (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
      rwa [Real.one_mul] at this
    have hneg_norm : (AmbientDualSpace.neg (iterOp φ0 (n + 1) z)).ambientNorm = (iterOp φ0 (n + 1) z).ambientNorm := by
      have h1 := (ambientBL X).norm_smul (-1) (iterOp φ0 (n + 1) z)
      rw [← (ambientBL X).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
          Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul] at h1
      exact h1
    have h2z : (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z))).ambientNorm ≤
        z.ambientNorm + z.ambientNorm := by
      calc (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (iterOp φ0 (n + 1) z))).ambientNorm
          ≤ (φ0.op.toFun z).ambientNorm + (AmbientDualSpace.neg (iterOp φ0 (n + 1) z)).ambientNorm :=
            (ambientBL X).norm_add_le _ _
        _ = (φ0.op.toFun z).ambientNorm + (iterOp φ0 (n + 1) z).ambientNorm := by rw [hneg_norm]
        _ ≤ z.ambientNorm + z.ambientNorm := Real.add_le_add hφz (Real.le_trans (hiter_norm (n + 1) z) hφz)
    have hceps : c * (z.ambientNorm + z.ambientNorm) ≤ eps := by
      have hlt : (z.ambientNorm + z.ambientNorm) * Real.inv eps < Real.ofNat (n + 1) := by
        rw [Real.ofNat_succ]
        have : Real.ofNat n < Real.ofNat n + 1 := by
          have := Real.add_lt_add_left Real.zero_lt_one (Real.ofNat n); rwa [Real.add_zero] at this
        exact Real.lt_trans hn this
      have h1 := Real.mul_le_mul_of_nonneg_right hlt.1 heps.1
      rw [Real.mul_assoc, Real.mul_comm (Real.inv eps), Real.mul_inv_cancel (Ne.symm heps.2), Real.mul_one] at h1
      have h2 := Real.mul_le_mul_of_nonneg_left h1 hc_pos.1
      have hinv : c * Real.ofNat (n + 1) = 1 := by
        dsimp only [c]; rw [Real.mul_comm, Real.mul_inv_cancel (Ne.symm hn1_pos.2)]
      rwa [← Real.mul_assoc, hinv, Real.one_mul] at h2
    exact Real.le_trans hge (Real.le_trans (Real.mul_le_mul_of_nonneg_left h2z hc_pos.1) hceps)
  have hz0 := (ambientBL X).norm_eq_zero hdiff0
  have h := congrArg (fun w => AmbientDualSpace.add w (φ0.op.toFun (φ0.op.toFun z))) hz0
  have h1 : AmbientDualSpace.add (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg (φ0.op.toFun (φ0.op.toFun z))))
      (φ0.op.toFun (φ0.op.toFun z)) = φ0.op.toFun z :=
    AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
      change (((φ0.op.toFun z).coord φ).val m + -((φ0.op.toFun (φ0.op.toFun z)).coord φ).val m) +
          ((φ0.op.toFun (φ0.op.toFun z)).coord φ).val m = ((φ0.op.toFun z).coord φ).val m
      rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
  have h2 : AmbientDualSpace.add AmbientDualSpace.zero (φ0.op.toFun (φ0.op.toFun z)) = φ0.op.toFun (φ0.op.toFun z) :=
    (ambientBL X).zero_add _
  rw [h1, h2] at h
  exact h.symm

-- The injective envelope E = φ0(Z) equipped with the Choi-Effros / Hamana lattice join u ∨_E v := φ0(u ∨_Z v)
noncomputable abbrev envelopeBL {X : BanachLattice.{u}} (φ0 : XMap X)
    (hidem : ∀ z : AmbientDualSpace X, φ0.op.toFun (φ0.op.toFun z) = φ0.op.toFun z) :
    BanachLattice.{u} where
  carrier := {z : AmbientDualSpace X // φ0.op.toFun z = z}
  zero := ⟨AmbientDualSpace.zero, φ0.op.map_zero⟩
  add u v := ⟨AmbientDualSpace.add u.1 v.1, by rw [φ0.op.map_add, u.2, v.2]⟩
  neg u := ⟨AmbientDualSpace.neg u.1, by rw [φ0.op.map_neg, u.2]⟩
  smul a u := ⟨AmbientDualSpace.smul a u.1, by rw [φ0.op.map_smul, u.2]⟩
  add_comm u v := Subtype.ext ((ambientBL X).add_comm u.1 v.1)
  add_assoc u v w := Subtype.ext ((ambientBL X).add_assoc u.1 v.1 w.1)
  zero_add u := Subtype.ext ((ambientBL X).zero_add u.1)
  add_left_neg u := Subtype.ext ((ambientBL X).add_left_neg u.1)
  one_smul u := Subtype.ext ((ambientBL X).one_smul u.1)
  mul_smul a b u := Subtype.ext ((ambientBL X).mul_smul a b u.1)
  smul_add a u v := Subtype.ext ((ambientBL X).smul_add a u.1 v.1)
  add_smul a b u := Subtype.ext ((ambientBL X).add_smul a b u.1)
  le u v := AmbientDualSpace.le u.1 v.1
  le_refl u := (ambientBL X).le_refl u.1
  le_antisymm h1 h2 := Subtype.ext ((ambientBL X).le_antisymm h1 h2)
  le_trans h1 h2 := (ambientBL X).le_trans h1 h2
  add_le_add_right h w := (ambientBL X).add_le_add_right h w.1
  smul_nonneg ha hu := (ambientBL X).smul_nonneg ha hu
  sup u v := ⟨φ0.op.toFun (AmbientDualSpace.sup u.1 v.1), hidem _⟩
  le_sup_left u v := by
    have h := φ0.op.map_le ((ambientBL X).le_sup_left u.1 v.1)
    rwa [u.2] at h
  le_sup_right u v := by
    have h := φ0.op.map_le ((ambientBL X).le_sup_right u.1 v.1)
    rwa [v.2] at h
  sup_le {u v w} hu hv := by
    have h := φ0.op.map_le ((ambientBL X).sup_le hu hv)
    rwa [w.2] at h
  norm u := u.1.ambientNorm
  norm_nonneg u := AmbientDualSpace.ambientNorm_nonneg u.1
  norm_eq_zero h := Subtype.ext ((ambientBL X).norm_eq_zero h)
  norm_smul a u := (ambientBL X).norm_smul a u.1
  norm_add_le u v := (ambientBL X).norm_add_le u.1 v.1
  norm_mono_abs {u v} h := by
    -- In E, |u|_E = φ0(|u|_Z) ≥ |u|_Z ≥ 0, and ‖φ0(|u|_Z)‖ ≤ ‖|u|_Z‖ = ‖u‖_Z, so ‖u‖_Z = ‖|u|_E‖_Z!
    have hnorm_abs_E : ∀ w : {z : AmbientDualSpace X // φ0.op.toFun z = z},
        w.1.ambientNorm = (φ0.op.toFun ((ambientBL X).abs w.1)).ambientNorm := by
      intro w
      have hge : AmbientDualSpace.le ((ambientBL X).abs w.1) (φ0.op.toFun ((ambientBL X).abs w.1)) := by
        apply (ambientBL X).sup_le
        · have h1 := φ0.op.map_le ((ambientBL X).le_sup_left w.1 (AmbientDualSpace.neg w.1))
          rwa [w.2] at h1
        · have h1 := φ0.op.map_le ((ambientBL X).le_sup_right w.1 (AmbientDualSpace.neg w.1))
          rwa [φ0.op.map_neg, w.2] at h1
      have hnn : AmbientDualSpace.le AmbientDualSpace.zero (φ0.op.toFun ((ambientBL X).abs w.1)) :=
        φ0.op.map_nonneg ((ambientBL X).abs_nonneg w.1)
      apply Real.le_antisymm
      · have hna : ((ambientBL X).abs w.1).ambientNorm = w.1.ambientNorm := (ambientBL X).norm_abs w.1
        rw [← hna]
        apply (ambientBL X).norm_mono_abs
        have h1a : (ambientBL X).sup ((ambientBL X).abs w.1) ((ambientBL X).neg ((ambientBL X).abs w.1)) =
            (ambientBL X).abs w.1 := (ambientBL X).abs_of_nonneg ((ambientBL X).abs_nonneg w.1)
        have h2a : (ambientBL X).sup (φ0.op.toFun ((ambientBL X).abs w.1)) ((ambientBL X).neg (φ0.op.toFun ((ambientBL X).abs w.1))) =
            φ0.op.toFun ((ambientBL X).abs w.1) := (ambientBL X).abs_of_nonneg hnn
        rw [h1a, h2a]
        exact hge
      · have h1 := Real.le_trans (φ0.op.norm_map_le ((ambientBL X).abs w.1))
          (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg _))
        rwa [Real.one_mul, (ambientBL X).norm_abs w.1] at h1
    rw [hnorm_abs_E u, hnorm_abs_E v]
    apply (ambientBL X).norm_mono_abs
    have hu_nn : AmbientDualSpace.le AmbientDualSpace.zero (φ0.op.toFun ((ambientBL X).abs u.1)) :=
      φ0.op.map_nonneg ((ambientBL X).abs_nonneg u.1)
    have hv_nn : AmbientDualSpace.le AmbientDualSpace.zero (φ0.op.toFun ((ambientBL X).abs v.1)) :=
      φ0.op.map_nonneg ((ambientBL X).abs_nonneg v.1)
    have h1a : (ambientBL X).sup (φ0.op.toFun ((ambientBL X).abs u.1)) ((ambientBL X).neg (φ0.op.toFun ((ambientBL X).abs u.1))) =
        φ0.op.toFun ((ambientBL X).abs u.1) := (ambientBL X).abs_of_nonneg hu_nn
    have h2a : (ambientBL X).sup (φ0.op.toFun ((ambientBL X).abs v.1)) ((ambientBL X).neg (φ0.op.toFun ((ambientBL X).abs v.1))) =
        φ0.op.toFun ((ambientBL X).abs v.1) := (ambientBL X).abs_of_nonneg hv_nn
    rw [h1a, h2a]
    exact h
  complete s hs := by
    rcases (ambientBL X).complete (fun n => (s n).1) hs with ⟨z, hz⟩
    have hfix : φ0.op.toFun z = z := by
      have hnorm0 : (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg z)).ambientNorm = 0 := by
        apply Real.le_antisymm _ (AmbientDualSpace.ambientNorm_nonneg _)
        apply Real.le_of_forall_pos_le_add; intro eps heps
        rw [Real.zero_add]
        let half := eps * Real.inv 2
        have hhalf : 0 < half := Real.mul_pos heps (Real.inv_pos Real.zero_lt_two')
        rcases hz half hhalf with ⟨N, hN⟩
        have h1 := hN N (Nat.le_refl N)
        have hsplit : AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg z) =
            AmbientDualSpace.add (φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1)))
              (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z)) := by
          rw [φ0.op.map_add, φ0.op.map_neg, (s N).2]
          exact AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
            change ((φ0.op.toFun z).coord φ).val m + -(z.coord φ).val m =
              (((φ0.op.toFun z).coord φ).val m + -((s N).1.coord φ).val m) + (((s N).1.coord φ).val m + -(z.coord φ).val m)
            rw [Real.add_assoc (((φ0.op.toFun z).coord φ).val m),
                ← Real.add_assoc (-((s N).1.coord φ).val m), Real.add_left_neg, Real.zero_add]
        rw [hsplit]
        have hneg_norm : (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1)).ambientNorm =
            (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z)).ambientNorm := by
          have heq : AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1) =
              AmbientDualSpace.neg (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z)) :=
            AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
              change (z.coord φ).val m + -((s N).1.coord φ).val m = -(((s N).1.coord φ).val m + -(z.coord φ).val m)
              rw [Real.neg_add, Real.neg_neg, Real.add_comm]
          rw [heq]
          have h := (ambientBL X).norm_smul (-1) (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z))
          rw [← (ambientBL X).toRealVecSpace.neg_eq_neg_one_smul, Real.abs_neg,
              Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul] at h
          exact h
        have hφ_le : (φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1))).ambientNorm ≤ half := by
          have h2 : (φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1))).ambientNorm ≤
              1 * (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1)).ambientNorm :=
            Real.le_trans (φ0.op.norm_map_le (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1)))
              (Real.mul_le_mul_of_nonneg_right φ0.contractive
                (AmbientDualSpace.ambientNorm_nonneg (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1))))
          rw [Real.one_mul, hneg_norm] at h2
          exact Real.le_trans h2 h1
        have h2h : half + half = eps := by
          dsimp only [half]
          rw [← Real.left_distrib, ← Real.one_mul (Real.inv 2), ← Real.right_distrib,
              ← Real.two_eq_one_add_one', Real.mul_inv_cancel (Ne.symm Real.zero_lt_two'.2), Real.mul_one]
        calc (AmbientDualSpace.add (φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1)))
              (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z))).ambientNorm
            ≤ (φ0.op.toFun (AmbientDualSpace.add z (AmbientDualSpace.neg (s N).1))).ambientNorm +
              (AmbientDualSpace.add (s N).1 (AmbientDualSpace.neg z)).ambientNorm :=
              (ambientBL X).norm_add_le _ _
          _ ≤ half + half := Real.add_le_add hφ_le h1
          _ = eps := h2h
      have h0 := (ambientBL X).norm_eq_zero hnorm0
      have h := congrArg (fun w => AmbientDualSpace.add w z) h0
      have h1 : AmbientDualSpace.add (AmbientDualSpace.add (φ0.op.toFun z) (AmbientDualSpace.neg z)) z = φ0.op.toFun z :=
        AmbientDualSpace.ext fun φ => DualALElem.ext fun m => by
          change (((φ0.op.toFun z).coord φ).val m + -(z.coord φ).val m) + (z.coord φ).val m = ((φ0.op.toFun z).coord φ).val m
          rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
      have h2 : AmbientDualSpace.add AmbientDualSpace.zero z = z := (ambientBL X).zero_add z
      rw [h1, h2] at h; exact h
    exact ⟨⟨z, hfix⟩, hz⟩

-- ============================================================================
-- MAIN THEOREM: RESOLUTION OF PROBLEM 4.5 (A. G. KUSRAEV, MAT. STUD. 2012)
-- Every real Banach lattice X has an injective envelope (E, ι).
-- ============================================================================
theorem problem_4_5_every_banach_lattice_has_injective_envelope (X : BanachLattice.{u}) :
    ∃ (E : BanachLattice.{u}) (ι : LatticeIsometry X E),
      IsInjectiveEnvelope.{u, v} X E ι := by
  rcases exists_minimal_XMap X with ⟨φ0, hmin⟩
  have hidem := minimal_XMap_idempotent φ0 hmin
  let E := envelopeBL φ0 hidem
  let ι : LatticeIsometry X E := {
    toFun := fun x => ⟨(embedX X).toFun x, φ0.fixes_X x⟩
    map_add := fun x y => Subtype.ext ((embedX X).map_add x y)
    map_smul := fun a x => Subtype.ext ((embedX X).map_smul a x)
    map_sup := fun x y => Subtype.ext (by
      change (embedX X).toFun (X.sup x y) = φ0.op.toFun (AmbientDualSpace.sup ((embedX X).toFun x) ((embedX X).toFun y))
      have hsup : (embedX X).toFun (X.sup x y) = AmbientDualSpace.sup ((embedX X).toFun x) ((embedX X).toFun y) :=
        (embedX X).map_sup x y
      rw [← hsup, φ0.fixes_X])
    map_norm := fun x => (embedX X).map_norm x
  }
  refine ⟨E, ι, ?_, ?_⟩
  · -- Part 1: E is 1-injective
    intro Y Y0 T0
    rw [Real.one_mul]
    let T0Z : PositiveOp Y0.toBanachLattice (ambientBL X) := {
      toFun := fun y0 => (T0.toFun y0).1
      map_add := fun y1 y2 => by rw [T0.map_add]
      map_smul := fun a y0 => by rw [T0.map_smul]
      map_nonneg := fun hy => T0.map_nonneg hy
      bounded := ⟨T0.opNorm, T0.opNorm_nonneg, fun y0 => T0.norm_map_le y0⟩
    }
    have hT0Z : T0Z.opNorm ≤ T0.opNorm := PositiveOp.opNorm_le T0Z T0.opNorm_nonneg fun y0 => T0.norm_map_le y0
    rcases ambient_isInjective.{u, v} X Y Y0 T0Z with ⟨TZ, hTZ_ext, hTZ_norm⟩
    rw [Real.one_mul] at hTZ_norm
    let T : PositiveOp Y E := {
      toFun := fun y => ⟨φ0.op.toFun (TZ.toFun y), hidem _⟩
      map_add := fun y1 y2 => Subtype.ext (by
        change φ0.op.toFun (TZ.toFun (Y.add y1 y2)) = AmbientDualSpace.add (φ0.op.toFun (TZ.toFun y1)) (φ0.op.toFun (TZ.toFun y2))
        rw [TZ.map_add, φ0.op.map_add])
      map_smul := fun a y => Subtype.ext (by
        change φ0.op.toFun (TZ.toFun (Y.smul a y)) = AmbientDualSpace.smul a (φ0.op.toFun (TZ.toFun y))
        rw [TZ.map_smul, φ0.op.map_smul])
      map_nonneg := fun hy => φ0.op.map_nonneg (TZ.map_nonneg hy)
      bounded := ⟨T0.opNorm, T0.opNorm_nonneg, fun y => by
        change (φ0.op.toFun (TZ.toFun y)).ambientNorm ≤ T0.opNorm * Y.norm y
        have h1 : (φ0.op.toFun (TZ.toFun y)).ambientNorm ≤ (TZ.toFun y).ambientNorm := by
          have := Real.le_trans (φ0.op.norm_map_le (TZ.toFun y))
            (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg _))
          rwa [Real.one_mul] at this
        have h2 := TZ.norm_map_le y
        have h3 := Real.mul_le_mul_of_nonneg_right (Real.le_trans hTZ_norm hT0Z) (Y.norm_nonneg y)
        exact Real.le_trans h1 (Real.le_trans h2 h3)⟩
    }
    refine ⟨T, fun y hy => Subtype.ext (by
      change φ0.op.toFun (TZ.toFun y) = (T0.toFun ⟨y, hy⟩).1
      rw [hTZ_ext y hy]; exact (T0.toFun ⟨y, hy⟩).2), ?_⟩
    exact PositiveOp.opNorm_le T T0.opNorm_nonneg fun y => by
      change (φ0.op.toFun (TZ.toFun y)).ambientNorm ≤ T0.opNorm * Y.norm y
      have h1 : (φ0.op.toFun (TZ.toFun y)).ambientNorm ≤ (TZ.toFun y).ambientNorm := by
        have := Real.le_trans (φ0.op.norm_map_le (TZ.toFun y))
          (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg _))
        rwa [Real.one_mul] at this
      have h2 := TZ.norm_map_le y
      have h3 := Real.mul_le_mul_of_nonneg_right (Real.le_trans hTZ_norm hT0Z) (Y.norm_nonneg y)
      exact Real.le_trans h1 (Real.le_trans h2 h3)
  · -- Part 2: Minimality (Definition 4.5 verbatim)
    intro F hFX hFinj u
    let idF : PositiveOp F.toBanachLattice F.toBanachLattice := {
      toFun := id
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_nonneg := fun h => h
      bounded := ⟨1, Real.zero_lt_one.1, fun w => by rw [Real.one_mul]; exact Real.le_refl _⟩
    }
    have hidF_norm : idF.opNorm ≤ 1 := PositiveOp.opNorm_le idF Real.zero_lt_one.1 fun w => by
      rw [Real.one_mul]; exact Real.le_refl _
    rcases hFinj E F idF with ⟨Q, hQ_ext, hQ_norm⟩
    rw [Real.one_mul] at hQ_norm
    have hQ1 : Q.opNorm ≤ 1 := Real.le_trans hQ_norm hidF_norm
    -- Lift Q ∘ φ0 to an XMap on Z
    let η : XMap X := {
      op := {
        toFun := fun z => (Q.toFun ⟨φ0.op.toFun z, hidem z⟩).1.1
        map_add := fun z1 z2 => by
          have h : (⟨φ0.op.toFun (AmbientDualSpace.add z1 z2), hidem _⟩ : E.carrier) =
              E.add ⟨φ0.op.toFun z1, hidem z1⟩ ⟨φ0.op.toFun z2, hidem z2⟩ :=
            Subtype.ext (φ0.op.map_add z1 z2)
          rw [h, Q.map_add]; rfl
        map_smul := fun a z => by
          have h : (⟨φ0.op.toFun (AmbientDualSpace.smul a z), hidem _⟩ : E.carrier) =
              E.smul a ⟨φ0.op.toFun z, hidem z⟩ :=
            Subtype.ext (φ0.op.map_smul a z)
          rw [h, Q.map_smul]; rfl
        map_nonneg := fun hz => Q.map_nonneg (φ0.op.map_nonneg hz)
        bounded := ⟨1, Real.zero_lt_one.1, fun z => by
          rw [Real.one_mul]
          have h1 : ((Q.toFun ⟨φ0.op.toFun z, hidem z⟩).1.1).ambientNorm ≤ (φ0.op.toFun z).ambientNorm := by
            have := Real.le_trans (Q.norm_map_le ⟨φ0.op.toFun z, hidem z⟩)
              (Real.mul_le_mul_of_nonneg_right hQ1 (AmbientDualSpace.ambientNorm_nonneg _))
            rwa [Real.one_mul] at this
          have h2 : (φ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
            have := Real.le_trans (φ0.op.norm_map_le z)
              (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
            rwa [Real.one_mul] at this
          exact Real.le_trans h1 h2⟩
      }
      contractive := PositiveOp.opNorm_le _ Real.zero_lt_one.1 fun z => by
        rw [Real.one_mul]
        have h1 : ((Q.toFun ⟨φ0.op.toFun z, hidem z⟩).1.1).ambientNorm ≤ (φ0.op.toFun z).ambientNorm := by
          have := Real.le_trans (Q.norm_map_le ⟨φ0.op.toFun z, hidem z⟩)
            (Real.mul_le_mul_of_nonneg_right hQ1 (AmbientDualSpace.ambientNorm_nonneg _))
          rwa [Real.one_mul] at this
        have h2 : (φ0.op.toFun z).ambientNorm ≤ z.ambientNorm := by
          have := Real.le_trans (φ0.op.norm_map_le z)
            (Real.mul_le_mul_of_nonneg_right φ0.contractive (AmbientDualSpace.ambientNorm_nonneg z))
          rwa [Real.one_mul] at this
        exact Real.le_trans h1 h2
      fixes_X := fun x => by
        have h1 : (⟨φ0.op.toFun ((embedX X).toFun x), hidem _⟩ : E.carrier) = ι.toFun x :=
          Subtype.ext (φ0.fixes_X x)
        change ((Q.toFun ⟨φ0.op.toFun ((embedX X).toFun x), hidem _⟩).1.1) = (embedX X).toFun x
        rw [h1, hQ_ext (ι.toFun x) (hFX x)]
        rfl
    }
    have hη_le : xmapLE φ0 η := fun z => by
      change ((Q.toFun ⟨φ0.op.toFun z, hidem z⟩).1.1).ambientNorm ≤ (φ0.op.toFun z).ambientNorm
      have := Real.le_trans (Q.norm_map_le ⟨φ0.op.toFun z, hidem z⟩)
        (Real.mul_le_mul_of_nonneg_right hQ1 (AmbientDualSpace.ambientNorm_nonneg _))
      rwa [Real.one_mul] at this
    have hη_ge := hmin η hη_le
    -- Apply minimality to w = u - Q(u) ∈ E: Q(w) = 0, so ‖w‖ = ‖φ0 w‖ ≤ ‖η w‖ = ‖Q w‖ = 0!
    let w : E.carrier := E.add u (E.neg (Q.toFun u).1)
    have hQw : Q.toFun w = F.toBanachLattice.zero := by
      dsimp only [w]
      rw [Q.map_add, Q.map_neg, hQ_ext (Q.toFun u).1 (Q.toFun u).2]
      exact F.toBanachLattice.toRealVecSpace.add_right_neg (Q.toFun u)
    have hnorm_w : w.1.ambientNorm ≤ 0 := by
      have h1 := hη_ge w.1
      rw [w.2] at h1
      have h2 : (⟨φ0.op.toFun w.1, hidem w.1⟩ : E.carrier) = w := Subtype.ext w.2
      change w.1.ambientNorm ≤ ((Q.toFun ⟨φ0.op.toFun w.1, hidem w.1⟩).1.1).ambientNorm at h1
      rw [h2, hQw] at h1
      change w.1.ambientNorm ≤ (AmbientDualSpace.zero (X := X)).ambientNorm at h1
      have h0 : (AmbientDualSpace.zero (X := X)).ambientNorm = 0 := (ambientBL X).norm_zero
      rwa [h0] at h1
    have hw0 : w = E.zero := E.norm_eq_zero (Real.le_antisymm hnorm_w (AmbientDualSpace.ambientNorm_nonneg _))
    have hu_eq : u = (Q.toFun u).1 := by
      have h := congrArg (fun v => E.add v (Q.toFun u).1) hw0
      dsimp only [w] at h
      rwa [E.add_assoc, E.add_left_neg, E.toRealVecSpace.add_zero, E.zero_add] at h
    rw [hu_eq]; exact (Q.toFun u).2

end InjectiveEnvelopeConstruction

end InjectiveEnvelopeBL

#print axioms InjectiveEnvelopeBL.problem_4_5_every_banach_lattice_has_injective_envelope








