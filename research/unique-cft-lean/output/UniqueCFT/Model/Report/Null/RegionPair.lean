module

public import UniqueCFT.Model.Report.Null.Regrid
import Mathlib.Tactic.Positivity

/-! An exact finite-region identity for table words outside a box
identifies the remote pairings of full, rapidly localized series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

theorem pair_of_exterior (h : Fixed P i μ n hn Δ K) (hL : Local K R) (a : P.menu.A)
    (f : ↥(localized P.menu.A)) (u : boundedSeries μ) (F : ℕ → (Site → P.menu.A) → ℝ)
    (hf : ∀ k, Continuous (F k))
    (hd : ∀ d : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d * |f.val x - F k x| ≤ D)
    (hp : ∀ (k : ℕ) (O : Finset Site), Disjoint O (box k) → ∀ x,
      (∫ y in Report.record O x, F k y ∂table μ hL) =
        ∫ X, (∑ j ∈ Finset.range (k/40),u.val j) X * Lift.record K O x X ∂μ.toMeasure) :
    RemotePair hL a f (∑' j,u.val j) := by
  let _ : Nonempty P.menu.A := ⟨a⟩
  intro B hB d
  obtain ⟨A,hA,ha,_⟩ := localized_iff.mp f.property d
  obtain ⟨D,hD,hz⟩ := hd d
  obtain ⟨C,hC,hc⟩ := series_tail u d
  let E := B * (12/P.menu.floor)
  have hE : 0 < E := by have := P.menu.pos; unfold E; positivity
  let v := ∑' j,u.val j
  refine ⟨A*E+D*B+(E*‖v‖+C*B),by positivity,?_⟩
  filter_upwards [influence h hB d] with k hk G hg hG
  let S := box (4*k)
  let O := S \ box k
  let g := fun x => Projection.mean μ K S x G
  let w := fun x : Site → P.menu.A => g (fun j => if j ∈ box k then a else x j)
  have hr : Reads S g := reads_mean μ K S G
  have hw : Reads O w := by
    intro x y hxy
    refine hr _ _ (fun j hj => ?_)
    by_cases h : j ∈ box k
    · simp only [ite_eq_left h]
    simp only [ite_eq_right h,hxy j (Finset.mem_sdiff.mpr ⟨hj,h⟩)]
  have hw' : ∀ x, |w x| ≤ B := fun _ => mean_bound hL _ _ hG
  have he : ∀ x, (1+(k:ℝ))^d * |g x - w x| ≤ E :=
    fun x => hk G hg hG x (fun j => if j ∈ box k then a else x j)
      (fun j hj => (ite_eq_right hj).symm)
  have ho : Disjoint O (box k) := Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  have ht : O ⊆ S := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have hq : 0 < (1+(k:ℝ))^d := by positivity
  let z := ∑ j ∈ Finset.range (k/40),u.val j
  have hh : (∫ x, F k x * w x ∂table μ hL) = ⟪readField μ hL a O w,z⟫ :=
    finite_transfer hL a (integrable_reading _ (hf k)) hw (hp k O ho)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ ⟪readField μ hL a O w,z⟫ _) hq.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [←hh]
    exact regrid_table a (localized_continuous f.property) (hf k) hr hw hA hD hq ha hw' (hz k) he
  rw [abs_sub_comm]
  exact regrid_field hL a v z ht hw hq hw' he (hc k)

end UniqueCFT.Report.Null
end
