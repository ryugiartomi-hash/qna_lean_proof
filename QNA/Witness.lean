import QNA.CoreQFT
import QNA.GroundBase

/-!
# QNA.Witness

Minimal consistency witnesses proving that `NomologicalLaws` and `LStar`
are jointly satisfiable (`Nonempty`), so theorems quantified over them
are not vacuously true. This is a toy structural model, not a physical
Hilbert-space construction.
-/

namespace QNA

/-- Toy scalar model over `Nat` satisfying every field of `ScalarModel`. -/
abbrev toyScalar : ScalarModel where
  R := Nat
  zero := 0
  one := 1
  two := 2
  add := Nat.add
  sub := Nat.sub
  mul := Nat.mul
  div := fun a _ => a
  abs := id
  sqrt := id
  lt := Nat.lt
  le := Nat.le
  sqrt_nonneg := Nat.zero_le
  lt_of_le_ne := Nat.lt_of_le_of_ne
  lt_irrefl := Nat.lt_irrefl
  lt_of_lt_of_le := Nat.lt_of_lt_of_le
  mul_zero_left := Nat.zero_mul
  mul_zero_right := Nat.mul_zero
  mul_pos := Nat.mul_pos
  mul_ne_zero := Nat.mul_ne_zero
  half_pos := Nat.zero_lt_one
  abs_pos_of_ne_zero := Nat.pos_of_ne_zero
  abs_mul := fun _ _ => rfl

/-- Toy inhabitant of `NomologicalLaws`. -/
abbrev witnessNomologicalLaws : NomologicalLaws where
  S := toyScalar
  TestFn := Unit
  State := Unit
  Op := Nat
  inner := fun _ _ => (1 : Nat)
  hbar := (1 : Nat)
  hbar_pos := Nat.zero_lt_one
  phi := fun _ => (1 : Nat)
  pi := fun _ => (1 : Nat)
  idOp := (1 : Nat)
  zeroOp := (0 : Nat)
  opMul := fun _ _ => (2 : Nat)
  comm := Nat.mul
  scaleI := Nat.mul
  exp := fun _ a => a
  L1 := fun _ _ => rfl
  L2 := fun _ => rfl
  robertson := fun _ _ _ => Nat.le_refl 1
  witnessState := ()
  f0 := ()
  g0 := ()
  inner_ne := Nat.one_ne_zero
  zero_phi_stddev := fun h => absurd (h ()) Nat.one_ne_zero
  zero_phi_comm := fun h => absurd (h ()) Nat.one_ne_zero
  scaleI_ne_zero := fun r hr => by
    change r * 1 ≠ 0
    rw [Nat.mul_one]
    exact hr

theorem nonempty_NomologicalLaws : Nonempty NomologicalLaws :=
  ⟨witnessNomologicalLaws⟩

/-- Toy inhabitant of `GroundBaseModel` in the non-geometric regime. -/
abbrev witnessGroundBase : GroundBaseModel where
  N := witnessNomologicalLaws
  Manifold := Unit
  NonGeomStruct := Unit
  M := ()
  Sng := ()
  hasClassicalLineElement := False
  metricFluctO1 := True
  reducesTo := fun _ _ => True
  Df5_iff := ⟨fun _ h => h, fun _ => trivial⟩

/-- Toy Planck parameters over `toyScalar`. -/
abbrev witnessPlanck : PlanckParams witnessNomologicalLaws where
  G := (1 : Nat)
  c := (1 : Nat)
  G_pos := Nat.zero_lt_one
  c_pos := Nat.zero_lt_one
  pow3 := id
  pow5 := id

/-- Toy inhabitant of `LStar`. -/
abbrev witnessLStar : LStar where
  base := witnessGroundBase
  planck := witnessPlanck
  L := (0 : Nat)
  τ := (0 : Nat)
  lemma_4 := fun _ => trivial
  P4 := False.elim

theorem nonempty_LStar : Nonempty LStar :=
  ⟨witnessLStar⟩

end QNA
