module

public import UniqueCFT.Entropy.Pulse.Variation.Step
public import UniqueCFT.Entropy.Pulse.Stages

/-! Two successive one-sided changes reach the common smaller exterior
from either endpoint. A common physical frame for the middle segments
then gives the required synchronized path in four changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {l p q r l' r' : Path} {d : Rejoins c V s} {D : RailSchedule N Ω R} {v : Vacuum Ω}

def Changes (d : Rejoins c V s) (D : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {l p q r l' r' : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (i : Bool) (m j : Index s p q), m ≤ j → m.val (!i) = j.val (!i) →
      LocalAlterations (placement d he hw D v) (placement d he hw' D v) (m,m) (j,j)

def Changes.single (ha : Changes d D v) (hs : Segments d D v)
    (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (hw' : Path.Straight (l'++p++r')) (i : Bool) {m j : Index s p q}
    (hm : m ≤ j) (hf : m.val (!i) = j.val (!i)) :
    SingleChange (placement d he hw D v) (placement d he hw' D v) (m,m) (j,j) :=
  SingleChange.of_frame i hm hm (moving_eq d he hw D v hf) (moving_eq d he hw' D v hf)
    (V.op * u.op l) (V.op * u.op l') (DiskSeam.fixes V u l) (DiskSeam.fixes V u l')
    (N.alg (middlePiece R h τ k p m.val).body) (N.alg (middlePiece R h τ k p j.val).body)
    (hs he hw m) (hs he hw j) (hs he hw' m) (hs he hw' j) (ha he hw hw' i m j hm hf)

theorem Changes.path (ha : Changes d D v) (hs : Segments d D v)
    (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (hw' : Path.Straight (l'++p++r')) (j k : Index s p q) :
    ChangePath (placement d he hw D v) (placement d he hw' D v) (j,j) (k,k) := by
  let m := lower he j k
  have h₁ : m ≤ j := show j.val ⊓ k.val ≤ j.val from inf_le_left
  have h₂ : m ≤ k := show j.val ⊓ k.val ≤ k.val from inf_le_right
  exact ChangePath.four
    (ha.single hs he hw hw' false (middle_le he h₁) rfl)
    (ha.single hs he hw hw' true (le_middle he h₁) rfl)
    (ha.single hs he hw hw' true (le_middle he h₂) rfl)
    (ha.single hs he hw hw' false (middle_le he h₂) rfl)

theorem Changes.stages (ha : Changes d D v) (hs : Segments d D v) : Stages c V s D v := by
  intro p q he l r l' r' hw hw'
  exact ⟨Index s p q,Index s p q,inferInstance,inferInstance,deformation d he hw,
    deformation d he hw',ha.path hs he hw hw' (first s p q) (last s p q)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
