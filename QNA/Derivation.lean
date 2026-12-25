import QNA.Modal
import QNA.CoreQFT

/-!
# QNA.Derivation

Lemmas 1–3, Corollary 1, and Theorem 1 (Sections 2.3).
Worlds are `NomologicalLaws` models; `satisfiesL` selects the admissible ones.
Only (N-Nec) and (K) are used.
-/

namespace QNA

/-- P1: the Robertson bound for `phi f` and `pi g`. -/
def P1 (N : NomologicalLaws) : Prop :=
  ∀ (ω : N.State) (f g : N.TestFn),
    N.S.le
      (N.S.mul (N.S.div N.S.one N.S.two) (N.S.abs (N.S.mul N.hbar (N.inner f g))))
      (N.S.mul (N.stddev ω (N.phi f)) (N.stddev ω (N.pi g)))

theorem lemma_1 (N : NomologicalLaws) : P1 N :=
  fun ω f g => N.robertson ω f g

/-- `ℏ ≠ 0`, from `ℏ > 0`. -/
theorem hbar_ne_zero (N : NomologicalLaws) : N.hbar ≠ N.S.zero := by
  intro h
  have hp := N.hbar_pos
  rw [h] at hp
  exact N.S.lt_irrefl _ hp

/-- Lemma 2: P1 implies strictly positive fluctuations, by reductio. -/
theorem lemma_2 (N : NomologicalLaws) : P1 N → F N := by
  intro hP1 ω f g hfg
  have habs : N.S.lt N.S.zero (N.S.abs (N.S.mul N.hbar (N.inner f g))) :=
    N.S.abs_pos_of_ne_zero (N.S.mul_ne_zero (hbar_ne_zero N) hfg)
  have hprod : N.S.lt N.S.zero
      (N.S.mul (N.stddev ω (N.phi f)) (N.stddev ω (N.pi g))) :=
    N.S.lt_of_lt_of_le (N.S.mul_pos N.S.half_pos habs) (hP1 ω f g)
  constructor
  · refine N.S.lt_of_le_ne (N.S.sqrt_nonneg _) ?_
    intro h
    rw [← h, N.S.mul_zero_left] at hprod
    exact N.S.lt_irrefl _ hprod
  · refine N.S.lt_of_le_ne (N.S.sqrt_nonneg _) ?_
    intro h
    rw [← h, N.S.mul_zero_right] at hprod
    exact N.S.lt_irrefl _ hprod

/-- If `¬ Qf`, the field operator vanishes for every test function. -/
theorem phi_zero_of_not_Qf (N : NomologicalLaws) (h : ¬ Qf N) :
    ∀ f, N.phi f = N.zeroOp :=
  fun f => Classical.byContradiction fun hf => h ⟨f, hf⟩

/-- Lemma 3 (Ax1): `F → Qf`, by contraposition. -/
theorem lemma_3 (N : NomologicalLaws) : F N → Qf N := by
  have contra : ¬ Qf N → ¬ F N := by
    intro hnQ hF
    have hpos := (hF N.witnessState N.f0 N.g0 N.inner_ne).1
    have hzero : N.stddev N.witnessState (N.phi N.f0) = N.S.zero :=
      N.zero_phi_stddev (phi_zero_of_not_Qf N hnQ) _ _
    rw [hzero] at hpos
    exact N.S.lt_irrefl _ hpos
  intro hF
  exact Classical.byContradiction fun hnQ => contra hnQ hF

/-- Corollary 1: `Qf` directly from the CCR. -/
theorem corollary_1 (N : NomologicalLaws) : Qf N := by
  apply Classical.byContradiction
  intro hnQ
  have hne : N.S.mul N.hbar (N.inner N.f0 N.g0) ≠ N.S.zero :=
    N.S.mul_ne_zero (hbar_ne_zero N) N.inner_ne
  apply N.scaleI_ne_zero _ hne
  rw [← N.L1]
  exact N.zero_phi_comm (phi_zero_of_not_Qf N hnQ) _ _

/-- Theorem 1: `□N F ∧ □N (F → Qf) ∧ □N Qf`. -/
theorem theorem_1 (satisfiesL : NomologicalLaws → Prop) :
    BoxN satisfiesL F ∧
    BoxN satisfiesL (fun N => F N → Qf N) ∧
    BoxN satisfiesL Qf := by
  -- 1. □N P1
  have h1 : BoxN satisfiesL P1 := n_nec (fun N _ => lemma_1 N)
  -- 2. □N (P1 → F)
  have h2 : BoxN satisfiesL (fun N => P1 N → F N) := n_nec (fun N _ => lemma_2 N)
  -- 3. (K)
  have h3 : BoxN satisfiesL P1 → BoxN satisfiesL F :=
    axiom_k (X := P1) (Y := F) h2
  -- 4. □N F
  have h4 : BoxN satisfiesL F := h3 h1
  -- 5. □N (F → Qf)
  have h5 : BoxN satisfiesL (fun N => F N → Qf N) := n_nec (fun N _ => lemma_3 N)
  -- 6. (K)
  have h6 : BoxN satisfiesL F → BoxN satisfiesL Qf :=
    axiom_k (X := F) (Y := Qf) h5
  -- 7. □N Qf
  have h7 : BoxN satisfiesL Qf := h6 h4
  exact ⟨h4, h5, h7⟩

end QNA
