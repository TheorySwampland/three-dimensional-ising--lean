module

public import StressTensor.IsingIII.RealTime.Word.Holomorphic
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Shift

/-! Move the real part of each insertion into its Schwartz test. The
remaining gaps may lie anywhere in the closed forward tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

theorem translation_gap (R : WightmanFamily 2) (a b : Point 2) {w : Tube.PointC}
    (hw : w ∈ Tube.closed) (x : GNS.space R) :
    GNS.translation R a (Tube.Z R (Tube.realPoint (b-a) + w) x) =
      Tube.Z R w (GNS.translation R b x) := by
  rw [Tube.Z_add R (Tube.real_closed _) hw, Tube.Z_real, ← ContinuousLinearMap.comp_apply,
    ← GNS.translation_add, add_sub_cancel, Tube.Z_translation R hw]

theorem translate_vector (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    (a : Config 2 (n+1)) {z w : Fin (n+1) → Tube.PointC}
    (hP : ∀ i, (P i).Spatial) (hz : ∀ i, z i ∈ Tube.closed) (hw : ∀ i, w i ∈ Tube.closed)
    (hg : ∀ i : Fin (n+1), ∀ hi : i.val+1 < n+1,
      z i = Tube.realPoint (a ⟨i.val+1, hi⟩ - a i) + w i) :
    GNS.translation R (a 0) (vector P f z) =
      vector P (fun i => (f i).compSubConstCLM ℂ (a i)) w := by
  induction n with
  | zero =>
    rw [vector_succ P f, vector_succ P _ w, vector_zero, vector_zero, Tube.Z_vacuum R (hz 0),
      Tube.Z_vacuum R (hw 0), (P 0).field_translation (hP 0) _ _
        (show Smooth R (GNS.vacuum R) from GNS.vector_smooth R Diamond.time []),
      GNS.translation_vacuum]
  | succ n ih =>
    have hzt : ∀ i, Fin.tail z i ∈ Tube.closed := fun i => hz i.succ
    have hx := Tube.smooth_Z R (hz 0) (smooth (Fin.tail P) (Fin.tail f) hzt)
    have he := ih (Fin.tail P) (Fin.tail f) (Fin.tail a) (w := Fin.tail w)
      (fun i => hP i.succ) hzt (fun i => hw i.succ)
      (fun i hi => hg i.succ (Nat.succ_lt_succ hi))
    have h₀ : z 0 = Tube.realPoint (Fin.tail a 0 - a 0) + w 0 := hg 0 (by simp)
    rw [vector_succ P f, vector_succ P _ w, (P 0).field_translation (hP 0) _ _ hx,
      h₀, translation_gap R _ _ (hw 0), he]
    rfl

theorem translate_scalar (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    (a : Config 2 n) {z w : Fin n → Tube.PointC}
    (hP : ∀ i, (P i).Spatial) (hz : ∀ i, z i ∈ Tube.closed) (hw : ∀ i, w i ∈ Tube.closed)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n,
      z i = Tube.realPoint (a ⟨i.val+1, hi⟩ - a i) + w i) :
    scalar P f z = scalar P (fun i => (f i).compSubConstCLM ℂ (a i)) w := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [scalar, scalar, ← GNS.inner_translation R (a 0), GNS.translation_vacuum,
      translate_vector P f a hP hz hw hg]

end StressTensor.IsingIII.RealTime.Word
end
