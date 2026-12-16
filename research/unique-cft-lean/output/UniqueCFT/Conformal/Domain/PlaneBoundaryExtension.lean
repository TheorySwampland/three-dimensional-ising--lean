module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryLine
public import UniqueCFT.Conformal.Domain.PlaneBoundaryRestriction

/-! The actual insertion test is obtained by restricting a product of
two one-dimensional heat factors, the spatial Fourier transform of the
slice, and the physical Fourier transform of the remaining word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction QFTInfra.Foundation QFTModel.Ising3D
open scoped SchwartzMap

variable {m : ℕ}

def packetTest (f : RealTest) (s t c b : ℝ) (ψ : Test 2 m) : Test 2 (m+1) :=
  inversePhysics (restrictPacket ((lineFactor t c).prependField
    ((lineFactor (-t) b).prependField
      ((spatialTest f s).tensorProduct
        (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint ψ))))))

theorem packetTest_formula (f : RealTest) (s t : ℝ) {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (ψ : Test 2 m) (ξ : Config 2 (m+1)) (hξ : PositiveMomenta ξ) :
    physics (packetTest f s t c b ψ) ξ = realPhase t (ξ 0 0) * insertFrequency f s c b ψ ξ := by
  rw [packetTest, physics_inversePhysics, restrictPacket_apply]
  simp only [pack, SchwartzMap.prependField_apply, Fin.cons_zero, Fin.cons_succ,
    SchwartzMap.tensorProduct_apply, splitFirst_fin_append, splitLast_fin_append]
  rw [lineFactor_apply t hc hξ.total, lineFactor_apply (-t) hb hξ.tail.total, totalTail_head]
  have he : realPhase t (ξ 0 0 + totalTail (Fin.tail ξ)) *
      realPhase (-t) (totalTail (Fin.tail ξ)) = realPhase t (ξ 0 0) := by
    rw [realPhase, realPhase, realPhase, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_neg]
    congr 1
    ring
  rw [spatialTest_apply, insertFrequency, physics_apply, ← he]
  ring

theorem packetTest_motion (f : RealTest) (ψ : Test 2 m) {s t c b : ℝ → ℝ} {a : ℝ}
    (hs : ContinuousAt s a) (ht : ContinuousAt t a)
    (hc : ContinuousAt c a) (hb : ContinuousAt b a) (hc' : 0 < c a) (hb' : 0 < b a) :
    ContinuousAt (fun x => packetTest f (s x) (t x) (c x) (b x) ψ) a := by
  have h₁ := (lineFactor_continuous (t := t a) hc').comp
    (f := fun x => (t x,c x)) (ht.prodMk hc)
  have h₂ := (lineFactor_continuous (t := -(t a)) hb').comp
    (f := fun x => (-(t x),b x)) (ht.neg.prodMk hb)
  have h₃ := (continuous_spatialTest f).continuousAt.comp hs
  have h₄ := (SchwartzMap.tensorProduct_continuous.continuousAt.comp
    (h₃.prodMk (continuousAt_const (y := physicsFourierFlatCLM
      (OSReconstruction.flattenSchwartzNPoint ψ)))))
  have h₅ := SchwartzMap.prependField_continuous.continuousAt.comp (h₂.prodMk h₄)
  exact inversePhysics.continuous.continuousAt.comp
    (restrictPacket.continuous.continuousAt.comp
      (SchwartzMap.prependField_continuous.continuousAt.comp (h₁.prodMk h₅)))

def standardInsertion : Insertion where
  test := packetTest
  formula := packetTest_formula
  euclidean f _ s c b hc hb ψ := by
    refine packetTest_motion f ψ continuousAt_const continuousAt_const
      (continuousAt_const.add continuousAt_id) (continuousAt_const.sub continuousAt_id) ?_ ?_
    · simpa using hc
    · simpa using hb
  real f _ c b hc hb ψ := continuous_iff_continuousAt.mpr fun _ =>
    packetTest_motion f ψ continuousAt_id continuousAt_id continuousAt_const continuousAt_const hc hb
  compact f hf c b _ _ ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hf.isCompact.image (continuous_apply 0))
    intro t ht
    by_contra h
    apply ht
    change packetTest f t t c b ψ = 0
    rw [packetTest, spatialTest_zero f h]
    simp

end UniqueCFT.GNS.Spectrum.Wick
end
