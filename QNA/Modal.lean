/-!
# QNA.Modal

Nomological modality relative to a set of laws `L` (Section 2.1, Definition 1).
`satisfiesL w` means: all laws in `L` hold in world `w`.
Only (N-Nec) and (K) are provided. No T, 4, or 5.
-/

namespace QNA

universe u

variable {W : Type u}

/-- Nomological necessity: `X` holds in every world satisfying `L`. -/
def BoxN (satisfiesL : W → Prop) (X : W → Prop) : Prop :=
  ∀ w, satisfiesL w → X w

/-- Nomological possibility, the dual of `BoxN`. -/
def DiamondN (satisfiesL : W → Prop) (X : W → Prop) : Prop :=
  ¬ BoxN satisfiesL (fun w => ¬ X w)

/-- (N-Nec): every consequence of `L` is nomologically necessary. -/
theorem n_nec {satisfiesL X : W → Prop}
    (h : ∀ w, satisfiesL w → X w) : BoxN satisfiesL X :=
  h

/-- Axiom K: `□(X → Y) → (□X → □Y)`. -/
theorem axiom_k {satisfiesL X Y : W → Prop}
    (hXY : BoxN satisfiesL (fun w => X w → Y w)) :
    BoxN satisfiesL X → BoxN satisfiesL Y :=
  fun hX w hw => hXY w hw (hX w hw)

end QNA
