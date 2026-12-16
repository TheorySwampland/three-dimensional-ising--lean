module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryKernel
import OSReconstruction.SCV.HeadFiberFubini

/-! Independent Schwartz factors are evaluated on a linear subspace
where the two decay variables are the total and the tail energy. The
map is injective even for an empty tail. Thus restriction is continuous
without a uniform nonzero lower bound on the heat parameters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction QFTInfra.Foundation QFTModel.Ising3D
open scoped SchwartzMap

variable {m : ℕ}

def spatialTest (f : RealTest) (s : ℝ) : 𝓢(Fin 2 → ℝ, ℂ) :=
  physicsFourierFlatCLM (SCV.schwartzPartialEval₁
    (SCV.headTailProductSchwartzCLM 2 (SchwartzMap.postcompCLM Complex.ofRealCLM f)) s)

theorem spatialTest_apply (f : RealTest) (s : ℝ) (y : Fin 2 → ℝ) :
    spatialTest f s y = spatial f s y := by
  rw [spatialTest, ← physicsFourierFlatCLM_integral]
  rfl

theorem continuous_spatialTest (f : RealTest) : Continuous (spatialTest f) :=
  physicsFourierFlatCLM.continuous.comp (SCV.continuous_schwartzPartialEval₁ _)

theorem spatialTest_zero (f : RealTest) {s : ℝ}
    (hs : s ∉ (fun x : Point 2 => x 0) '' tsupport (f : Point 2 → ℝ)) :
    spatialTest f s = 0 := by
  have h : SCV.schwartzPartialEval₁
      (SCV.headTailProductSchwartzCLM 2 (SchwartzMap.postcompCLM Complex.ofRealCLM f)) s = 0 := by
    apply SchwartzMap.ext
    intro x
    have hz : Fin.cons s x ∉ tsupport (f : Point 2 → ℝ) :=
      fun hx => hs ⟨_,hx,Fin.cons_zero _ _⟩
    change (f (Fin.cons s x) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]
  rw [spatialTest, h, map_zero]

abbrev PlaneCoordinates (m : ℕ) := Fin (2 + m * 3 + 1 + 1) → ℝ

def pack (ξ : Config 2 (m+1)) : PlaneCoordinates m :=
  Fin.cons (totalTail ξ) (Fin.cons (totalTail (Fin.tail ξ))
    (Fin.append (Fin.tail (ξ 0)) (flattenCLEquivReal m 3 (Fin.tail ξ))))

theorem pack_add (ξ η : Config 2 (m+1)) :
    pack (ξ+η) = pack ξ + pack η := by
  have ht : Fin.tail (ξ+η) = Fin.tail ξ + Fin.tail η := rfl
  unfold pack
  rw [ht, map_add]
  ext i
  cases i using Fin.cases with
  | zero => simp [totalTail, Finset.sum_add_distrib]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [totalTail, Finset.sum_add_distrib]
    | succ i =>
      cases i using Fin.addCases with
      | left i => simp [Fin.tail]
      | right i => simp

theorem pack_smul (c : ℝ) (ξ : Config 2 (m+1)) :
    pack (c • ξ) = c • pack ξ := by
  have ht : Fin.tail (c • ξ) = c • Fin.tail ξ := rfl
  unfold pack
  rw [ht, map_smul]
  ext i
  cases i using Fin.cases with
  | zero => simp [totalTail, Finset.mul_sum]
  | succ i =>
    cases i using Fin.cases with
    | zero => simp [totalTail, Finset.mul_sum]
    | succ i =>
      cases i using Fin.addCases with
      | left i => simp [Fin.tail]
      | right i => simp

def packLinear {m : ℕ} : Config 2 (m+1) →ₗ[ℝ] PlaneCoordinates m where
  toFun := pack
  map_add' := pack_add
  map_smul' := pack_smul

theorem pack_injective : Function.Injective (packLinear (m := m)) := by
  intro ξ η h
  change pack ξ = pack η at h
  have htail : Fin.tail ξ = Fin.tail η := by
    apply (flattenCLEquivReal m 3).injective
    ext i
    simpa [pack] using congrFun h (i.natAdd 2).succ.succ
  ext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      have he : totalTail ξ = totalTail η := by simpa [pack] using congrFun h 0
      rwa [totalTail_head, totalTail_head η, htail, add_left_inj] at he
    | succ j => simpa [pack, Fin.tail] using congrFun h (j.castAdd (m*3)).succ.succ
  | succ i => exact congrFun (congrFun htail i) j

def restrictPacket {m : ℕ} : 𝓢(PlaneCoordinates m, ℂ) →L[ℂ] Test 2 (m+1) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ packLinear.toContinuousLinearMap.hasTemperateGrowth
    (packLinear.injective_iff_antilipschitz.mp pack_injective).choose_spec.2

theorem restrictPacket_apply (F : 𝓢(PlaneCoordinates m, ℂ)) (ξ : Config 2 (m+1)) :
    restrictPacket F ξ = F (pack ξ) := rfl

end UniqueCFT.GNS.Spectrum.Wick
end
