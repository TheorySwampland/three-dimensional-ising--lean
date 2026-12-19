module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Cut
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Continuation
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Action
import StressTensor.IsingIII.Tilt.Reading.Main
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

/-! The canonical spectral vectors give both the compact word boundary
and the undifferentiated reading at every strictly separating Ward cut.
Analyticity under common Euclidean time shifts removes positivity of
the time coordinates of the original word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsContinuation SeparatedKernel)
open UniqueCFT UniqueCFT.GNS.Spectrum

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward (Vectors HasVectorBoundary)

variable {Λ : Type*} {W : JointDistribution 2 Λ} {K : SeparatedKernel Λ}

/-- In particular, the cut formula holds for any analytic continuation
with the prescribed ordered boundary. -/
theorem reads_of_continuation (hs : JointSpectralSupport W) (hK : IsContinuation W K) :
    Reads W K := by
  intro A ha
  let q (t : ℝ) := Block.future t A.x
  have hm (t : ℝ) : StrictMono (fun i => q t i 0) := by
    intro i j hij
    simp only [q, Block.future_time]
    exact sub_lt_sub_right (ha hij) _
  have han : AnalyticOnNhd ℝ (fun t => K A.size A.label (q t)) Set.univ := by
    intro t _
    have hi : Function.Injective (q t) := fun i j hij =>
      (hm t).injective (congrFun hij 0)
    have hq : AnalyticAt ℝ q t :=
      (analyticAt_const (v := A.x)).sub ((analyticAt_id (𝕜 := ℝ) (z := t)).smul
        (analyticAt_const (v := fun _ : Fin A.size => Radial.axis 0)))
    exact (hK.analytic _ _ _ hi).comp_of_eq hq rfl
  have he : (fun t => K A.size A.label (q t)) =ᶠ[𝓝 (Block.origin A.x)]
      (fun _ => Block.read W A) := by
    have hp : ∀ᶠ t in 𝓝 (Block.origin A.x), ∀ i, t < A.x i 0 :=
      eventually_all.mpr fun i => Iio_mem_nhds (Block.origin_lt A.x i)
    filter_upwards [hp] with t ht
    have hpos (i) : 0 < q t i 0 := by
      rw [show q t i 0 = A.x i 0 - t from Block.future_time t A.x i]
      exact sub_pos.mpr (ht i)
    exact (Tilt.strict_reading hs hK A.label hpos (hm t)).trans
      ((wick_at hs A.label A.x t ht ha).symm.trans (ordered_read hs A ha))
  have hh := congrFun (han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) 0
  have h0 : q 0 = A.x := by
    funext i
    simp [q, Block.future]
  rw [h0] at hh
  exact hh

variable [CompleteSpace H] {J : JointField 2 H Λ}
    (hJ : J.IsRegular) (hW : J.Represents W)

/-- A single choice of vector representatives for all labels, including
words of length zero. -/
def vectors : Vectors H Λ := fun _ l => point (distribution hJ hW l)

theorem hasVectorBoundary (hs : JointSpectralSupport W) :
    HasVectorBoundary J (vectors hJ hW) := by
  refine ⟨fun n l L => (point_weak_boundary _ (distribution_support hJ hW hs l) L).holo, ?_⟩
  intro n l L f hf η hη
  have hb := point_weak_boundary _ (distribution_support hJ hW hs l) L
  have he : distribution hJ hW l (realTensor f) =
      J.wordVector l (fun j => JointField.complexify (f j)) :=
    distribution_word hJ hW l _ _ (SchwartzMap.productTensor_apply _)
  simpa only [vectors, realTensor_apply, he] using
    hb.limit (realTensor f) (realTensor_compact hf) η hη

theorem cut_past (x : Config 2 n) (a : ℝ) :
    (fun i : Fin n => let y := x i.rev; ![a - y 0,y 1,y 2]) = Block.past a x := by
  funext i j
  fin_cases j <;> simp [Block.past, Radial.axis, Wick.timeMirror_apply,
    QFTInfra.OsterwalderSchraderAxiom.timeReflection]

theorem cut_future (x : Config 2 n) (a : ℝ) :
    (fun j : Fin n => let y := x j; ![y 0 - a,y 1,y 2]) = Block.future a x := by
  funext i j
  fin_cases j <;> simp [Block.future, Radial.axis]

/-- The first conjunct of the Ward cut action, without a locality
restriction on the labels. -/
theorem cut_reading (hs : JointSpectralSupport W) (hK : IsContinuation W K)
    (n m : ℕ) (l : Fin (n + m) → Λ) (x : Config 2 (n + m))
    (hx : StrictMono (fun i => x i 0)) (a : ℝ)
    (hl : ∀ i : Fin n, x (Fin.castAdd m i) 0 < a)
    (hr : ∀ j : Fin m, a < x (Fin.natAdd n j) 0) :
    let L := vectors hJ hW n (fun i => J.adjoint (l (Fin.castAdd m i.rev)))
      (wickRotate fun i : Fin n =>
        let y := x (Fin.castAdd m i.rev)
        ![a - y 0, y 1, y 2])
    let R := vectors hJ hW m (fun j => l (Fin.natAdd n j))
      (wickRotate fun j : Fin m =>
        let y := x (Fin.natAdd n j)
        ![y 0 - a, y 1, y 2])
    ⟪L,R⟫_ℂ = K (n + m) l x := by
  let L : Block Λ := ⟨n,fun i => l (Fin.castAdd m i),fun i => x (Fin.castAdd m i)⟩
  let R : Block Λ := ⟨m,fun j => l (Fin.natAdd n j),fun j => x (Fin.natAdd n j)⟩
  have hL : L.Before a := ⟨fun i j hij =>
    hx (show Fin.castAdd m i < Fin.castAdd m j from hij),hl⟩
  have hR : R.After a := ⟨fun i j hij =>
    hx (show Fin.natAdd n i < Fin.natAdd n j from Nat.add_lt_add_left hij n),hr⟩
  have he := (reads_of_continuation hs hK (L ++ R) (Block.strict_append hL hR)).trans
    (Block.cut hJ hW hs hL hR)
  have hc : K (n+m) l x = ⟪Block.left hJ hW a L,Block.right hJ hW a R⟫_ℂ := by
    simpa only [Block.append_eq, L, R, Fin.append_castAdd_natAdd] using he
  rw [hc]
  simp only [Block.left, Block.right, ← cut_past, ← cut_future]
  rfl

#check @reads_of_continuation
#print axioms reads_of_continuation
#check @vectors
#print axioms vectors
#check @hasVectorBoundary
#print axioms hasVectorBoundary
#check @cut_past
#print axioms cut_past
#check @cut_future
#print axioms cut_future
#check @cut_reading
#print axioms cut_reading

end StressTensor.IsingIII.OPE.Buffered.Tube
end
