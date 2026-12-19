module

public import StressTensor.IsingIII.RealTime.Word.Joint
public import StressTensor.IsingIII.RealTime.Tube.Regular

/-! Continuous multilinearity of every graph coordinate and of the
vacuum expectation, including displacements on the tube boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open Function (update)

variable (P : Fin n → PointMatrix R) (z : Fin n → Tube.PointC) (hz : ∀ j, z j ∈ Tube.closed)

include hz in
theorem vector_add (f : Fin n → 𝓢(Point 2, ℂ)) (i : Fin n) (g h : 𝓢(Point 2, ℂ)) :
    vector P (update f i (g+h)) z =
      vector P (update f i g) z + vector P (update f i h) z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have ht : ∀ j, Fin.tail z j ∈ Tube.closed := fun j => hz j.succ
    have hs (u : Fin n → 𝓢(Point 2, ℂ)) :=
      Tube.smooth_Z R (hz 0) (smooth (Fin.tail P) u ht)
    cases i using Fin.cases with
    | zero =>
      simp only [vector_succ, Function.update_self, Fin.tail_update_zero]
      exact (P 0).test_add _ _ (hs _)
    | succ i =>
      simp only [vector_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih (Fin.tail P) (Fin.tail z) ht (Fin.tail f) i, map_add]
      exact (P 0).field_add _ (hs _) (hs _)

include hz in
theorem vector_smul (f : Fin n → 𝓢(Point 2, ℂ)) (i : Fin n) (c : ℂ) (g : 𝓢(Point 2, ℂ)) :
    vector P (update f i (c • g)) z = c • vector P (update f i g) z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have ht : ∀ j, Fin.tail z j ∈ Tube.closed := fun j => hz j.succ
    have hs (u : Fin n → 𝓢(Point 2, ℂ)) :=
      Tube.smooth_Z R (hz 0) (smooth (Fin.tail P) u ht)
    cases i using Fin.cases with
    | zero =>
      simp only [vector_succ, Function.update_self, Fin.tail_update_zero]
      exact (P 0).test_smul _ _ (hs _)
    | succ i =>
      simp only [vector_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih (Fin.tail P) (Fin.tail z) ht (Fin.tail f) i, map_smul]
      exact (P 0).field_smul _ _ (hs _)

/-- The full family of graph coordinates as continuous multilinear maps. -/
def graphMultilinear (k : ℕ) : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => 𝓢(Point 2, ℂ)) (GNS.space R) where
  toFun f := Tube.power R k (vector P f z)
  map_update_add' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst f i g h
    have he : inst = d := Subsingleton.elim _ _
    subst inst
    rw [vector_add P z hz f i g h, Tube.power_add R (smooth P _ hz) (smooth P _ hz)]
  map_update_smul' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro inst f i c g
    have he : inst = d := Subsingleton.elim _ _
    subst inst
    rw [vector_smul P z hz f i c g, Tube.power_smul R (smooth P _ hz)]
    rfl
  cont := continuous_test P hz k

theorem graphMultilinear_apply (k : ℕ) (f : Fin n → 𝓢(Point 2, ℂ)) :
    graphMultilinear P z hz k f = Tube.power R k (vector P f z) := rfl

def multilinear : ContinuousMultilinearMap ℂ (fun _ : Fin n => 𝓢(Point 2, ℂ)) ℂ :=
  (innerSL ℂ (GNS.vacuum R)).compContinuousMultilinearMap (graphMultilinear P z hz 0)

theorem multilinear_apply (f : Fin n → 𝓢(Point 2, ℂ)) :
    multilinear P z hz f = scalar P f z := rfl

end StressTensor.IsingIII.RealTime.Word
end
