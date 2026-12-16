module

public import UniqueCFT.Conformal.Transfer.Bilateral.Continuity
public import UniqueCFT.Conformal.Transfer.Bilateral.Product

/-! Separate continuity on the two ends gives an extension from unit
probes to bounded readings. The other end is kept bounded throughout
each application of density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Coupling QFTInfra.Foundation QFTModel.Ising3D GNS.Spectrum.Wick
open UniqueCFT.Transfer (cylinderSet local_cylinder_dense)
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U : Set (Point 2)}
    {x : Single.Plane μ →L[ℝ] Single.Plane μ} {w : Lp ℝ 2 μ.toMeasure}

theorem extend (hp : MeasurePreserving timeMirror.sample μ.toMeasure μ.toMeasure)
    (h : ∀ F G : Probe U, ⟪plane μ (F.value μ),x (plane μ (G.value μ))⟫ = ⟪w,F.product G μ⟫)
    (F : Lp ℝ 2 μ.toMeasure) (hF : F ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure)
    (G : Lp ℝ 2 μ.toMeasure) (hG : G ∈ lpMeas ℝ ℝ (localField U) 2 μ.toMeasure)
    (hb : EssBounded G) :
    ⟪plane μ F,x (plane μ G)⟫ = inserted w F G := by
  have hc (f g : Lp ℝ 2 μ.toMeasure) (hf : f ∈ cylinderSet μ U) (hg : g ∈ cylinderSet μ U) :
      ⟪plane μ f,x (plane μ g)⟫ = inserted w f g := by
    obtain ⟨P,s,rfl⟩ := scale_probe hf
    obtain ⟨Q,t,rfl⟩ := scale_probe hg
    rw [map_smul,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
      h,inserted_smul hp]
    exact congrArg (fun y => s * (t * y)) (P.product_pair Q hp w)
  have hr (f : Lp ℝ 2 μ.toMeasure) (hf : f ∈ cylinderSet μ U) :
      ⟪plane μ f,x (plane μ G)⟫ = inserted w f G := by
    have he := isClosed_eq (continuous_const (y := plane μ f) |>.inner
      (x.continuous.comp (plane μ).continuous)) (inserted_right hp w (cylinder_bounded hf))
    exact closure_minimal (s := cylinderSet μ U) (fun g hg => hc f g hf hg) he
      (local_cylinder_dense μ U hG)
  have he := isClosed_eq ((plane μ).continuous.inner (continuous_const (y := x (plane μ G))))
    (inserted_left hp w hb)
  exact closure_minimal (s := cylinderSet μ U) (fun f hf => hr f hf) he (local_cylinder_dense μ U hF)

end UniqueCFT.StripWindow.Interior.Bilateral
end
