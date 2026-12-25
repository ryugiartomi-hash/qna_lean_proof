/-!
# QNA.CoreQFT

Abstract scalar model, the laws L, and definitions Df1 and Df2.
Lean 4 core only. Status: not yet compiled.

Remark 1: the Mandelstam–Tamm energy–time relation is NOT a basic premise.
In a stationary state (e.g. the vacuum) ΔE = 0 and Δt diverges, so it does not
guarantee ΔE > 0. Positivity is grounded in the field–momentum relation.
-/

namespace QNA

/-- Minimal abstract real scalars. -/
structure ScalarModel where
  R : Type
  (zero one two : R)
  (add sub mul div : R → R → R)
  (abs sqrt : R → R)
  (lt le : R → R → Prop)
  sqrt_nonneg : ∀ x, le zero (sqrt x)
  lt_of_le_ne : ∀ {a b : R}, le a b → a ≠ b → lt a b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_of_lt_of_le : ∀ {a b c : R}, lt a b → le b c → lt a c
  mul_zero_left : ∀ a, mul zero a = zero
  mul_zero_right : ∀ a, mul a zero = zero
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  mul_ne_zero : ∀ {a b : R}, a ≠ zero → b ≠ zero → mul a b ≠ zero
  half_pos : lt zero (div one two)
  abs_pos_of_ne_zero : ∀ {a : R}, a ≠ zero → lt zero (abs a)
  abs_mul : ∀ a b, abs (mul a b) = mul (abs a) (abs b)

/-- Standard deviation: `sqrt (⟨A²⟩ - ⟨A⟩²)`. -/
def stddevOf (S : ScalarModel) {State Op : Type}
    (exp : State → Op → S.R) (opMul : Op → Op → Op)
    (ω : State) (A : Op) : S.R :=
  S.sqrt (S.sub (exp ω (opMul A A)) (S.mul (exp ω A) (exp ω A)))

/-- The laws L together with their data model. -/
structure NomologicalLaws where
  S : ScalarModel
  TestFn : Type
  State : Type
  Op : Type
  /-- Real inner product `⟨f, g⟩`. -/
  inner : TestFn → TestFn → S.R
  hbar : S.R
  hbar_pos : S.lt S.zero hbar
  phi : TestFn → Op
  pi : TestFn → Op
  /-- Identity operator `𝟙`. -/
  idOp : Op
  zeroOp : Op
  opMul : Op → Op → Op
  comm : Op → Op → Op
  /-- `scaleI r A` represents `i * r • A`. -/
  scaleI : S.R → Op → Op
  exp : State → Op → S.R
  /-- L1: canonical commutation relations. -/
  L1 : ∀ f g, comm (phi f) (pi g) = scaleI (S.mul hbar (inner f g)) idOp
  /-- L2: states are normalized. -/
  L2 : ∀ ω, exp ω idOp = S.one
  /-- Robertson inequality for `phi f` and `pi g`. -/
  robertson : ∀ ω f g,
    S.le
      (S.mul (S.div S.one S.two) (S.abs (S.mul hbar (inner f g))))
      (S.mul (stddevOf S exp opMul ω (phi f))
             (stddevOf S exp opMul ω (pi g)))
  -- Non-degeneracy conditions (Lemma 3 and Corollary 1)
  witnessState : State
  f0 : TestFn
  g0 : TestFn
  inner_ne : inner f0 g0 ≠ S.zero
  zero_phi_stddev : (∀ f, phi f = zeroOp) →
    ∀ ω f, stddevOf S exp opMul ω (phi f) = S.zero
  zero_phi_comm : (∀ f, phi f = zeroOp) →
    ∀ f g, comm (phi f) (pi g) = zeroOp
  scaleI_ne_zero : ∀ r : S.R, r ≠ S.zero → scaleI r idOp ≠ zeroOp

/-- `Δ_ω A` in the model `N`. -/
def NomologicalLaws.stddev (N : NomologicalLaws)
    (ω : N.State) (A : N.Op) : N.S.R :=
  stddevOf N.S N.exp N.opMul ω A

/-- Df1: quantum fluctuations are strictly positive. -/
def F (N : NomologicalLaws) : Prop :=
  ∀ (ω : N.State) (f g : N.TestFn), N.inner f g ≠ N.S.zero →
    N.S.lt N.S.zero (N.stddev ω (N.phi f)) ∧
    N.S.lt N.S.zero (N.stddev ω (N.pi g))

/-- Df2: the field operator is not identically zero. -/
def Qf (N : NomologicalLaws) : Prop :=
  ∃ f, N.phi f ≠ N.zeroOp

end QNA
