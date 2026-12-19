module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
public import UniqueCFT.Conformal.DistributionMoment
import UniqueCFT.Field.ReflectionBump
import UniqueCFT.Field.Spectrum.Reflection
import UniqueCFT.Field.Spectrum.Mirror

/-! Ordered supports stay away from collisions after the first block
is reflected and appended to the second. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

local notation "θ" => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2

variable {n m : ℕ}

private theorem reflect_twice (x : Point 2) : θ (θ x) = x := by
  ext i
  by_cases h : i = 0 <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection,h]

private theorem reflect_test (f : RealTest) :
    ⇑(reflectTest f) = ⇑f ∘ Wick.timeMirror.motion := by
  funext x
  rw [reflectTest_apply, Function.comp_apply, Wick.timeMirror_apply]

theorem ordered_of_support (u : OrderedTest n) {x : Config 2 n}
    (hx : ∀ i, x i ∈ tsupport ⇑(u.f i)) : Ordered x :=
  ⟨fun i => u.positive i _ (hx i), fun i j hij => u.ordered i j hij _ (hx i) _ (hx j)⟩

theorem ordered_of_weight (u : OrderedTest n) {x : Config 2 n}
    (hx : x ∈ tsupport (wardProduct u.f)) : Ordered x :=
  ordered_of_support u (tsupport_wardProduct _ hx)

theorem reflected_compact (u : OrderedTest n) (v : OrderedTest m) :
    HasCompactSupport (wardProduct (Wick.reflectedTests u v)) := by
  apply hasCompactSupport_wardProduct
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · rw [Wick.reflectedTests, Fin.append_left, reflect_test]
    exact (u.compact i).comp_homeomorph Wick.timeMirror.motion
  · rw [Wick.reflectedTests, Fin.append_right]
    exact v.compact j

theorem reflected_injective (u : OrderedTest n) (v : OrderedTest m)
    (p : Config 2 (n+m)) (hp : p ∈ tsupport (wardProduct (Wick.reflectedTests u v))) :
    Function.Injective p := by
  let x : Config 2 n := fun i => θ (p (Fin.castAdd m i))
  let y : Config 2 m := fun j => p (Fin.natAdd n j)
  have h := tsupport_wardProduct _ hp
  have hx : Ordered x := by
    apply ordered_of_support u
    intro i
    have hi := h (Fin.castAdd m i)
    rw [Wick.reflectedTests, Fin.append_left, reflect_test, tsupport_comp_eq_preimage,
      Set.mem_preimage, Wick.timeMirror_apply] at hi
    exact hi
  have hy : Ordered y := by
    apply ordered_of_support v
    intro j
    have hj := h (Fin.natAdd n j)
    rw [Wick.reflectedTests, Fin.append_right] at hj
    exact hj
  have he : Fin.append (fun i => θ (x i)) y = p := by
    simp only [x, y, reflect_twice, Fin.append_castAdd_natAdd]
  exact he ▸ reflected_append_injective hx.1 hy.1 hx.injective hy.injective

theorem reflected_weight (u : OrderedTest n) (v : OrderedTest m)
    (x : Config 2 n) (y : Config 2 m) :
    wardProduct (Wick.reflectedTests u v) (Fin.append (fun i => θ (x i)) y) =
      wardProduct u.f x * wardProduct v.f y := by
  simp only [wardProduct, Fin.prod_univ_add, Wick.reflectedTests, Fin.append_left, Fin.append_right,
    reflectTest_apply, reflect_twice]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
