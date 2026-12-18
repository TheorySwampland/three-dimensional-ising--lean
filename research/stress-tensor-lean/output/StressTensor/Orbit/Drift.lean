module

public import StressTensor.Orbit.Place
import UniqueCFT.Lattice.Even.WickLimit

/-! Independent shifts of a pair of reflected slots preserve the lower
distance bound on each loop. Distinct centers still collide only on a
null set, without any condition on their separation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D StressTensor.Separation
open scoped Topology

variable {R B δ : ℝ} {f : Point 2 → ℝ}
    {g h : Fin 4} {u v : Shift}

theorem ae_shift_ne (R : ℝ) (g h : Fin 4) (u v : Point 2) :
    ∀ᵐ x ∂configurationVolume R 2, act g (x 0) + u ≠ act h (x 1) + v := by
  have he : ∀ᵐ z ∂(localVolume R).prod (localVolume R),
      act g z.1 + u ≠ act h z.2 + v := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine Eventually.of_forall fun x => ?_
      have hi : ∀ᵐ y ∂localVolume R, y ≠ act h (act g x + u - v) :=
        ae_restrict_of_ae (volume.ae_ne _)
      filter_upwards [hi] with y hy
      intro e
      apply hy
      rw [e,add_sub_cancel_right,act_twice]
    exact (isOpen_ne_fun (((continuous_act g).comp continuous_fst).add continuous_const)
      (((continuous_act h).comp continuous_snd).add continuous_const)).measurableSet
  exact (measurePreserving_finTwoArrow (localVolume R)).quasiMeasurePreserving.ae he

theorem ae_independent (q : Plan 2 (2*2)) (R : ℝ) :
    ∀ᵐ x ∂configurationVolume R 2, ∀ i j, q.vertex i ≠ q.vertex j →
      q.loc x i ≠ q.loc x j := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [ae_shift_ne R (q.mirror i) (q.mirror j) (q.shift i) (q.shift j),
    ae_shift_ne R (q.mirror j) (q.mirror i) (q.shift j) (q.shift i)] with x hi hj
  intro hn
  unfold Plan.loc
  have he : q.vertex i = 0 ∧ q.vertex j = 1 ∨ q.vertex i = 1 ∧ q.vertex j = 0 := by omega
  rcases he with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
  · rwa [h₀,h₁]
  rw [h₁,h₀]
  exact hj.symm

theorem mirror_gap {x : Point 2} {i j : Fin 2} (hne : i ≠ j)
    (hg : δ ≤ ‖act g x - act h x‖) : δ ≤ ‖act (![g,h] i) x - act (![g,h] j) x‖ := by
  have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hg
  rw [norm_sub_rev]
  exact hg

theorem drift_gap {x y s t : Point 2} (hs : ‖s‖ ≤ δ/4) (ht : ‖t‖ ≤ δ/4)
    (hg : δ ≤ ‖x-y‖) : δ/2 ≤ ‖x + s - (y + t)‖ := by
  have he : x-y = x+s-(y+t) + (t-s) := by abel
  rw [he] at hg
  have hp := hg.trans (norm_add_le _ _)
  linarith [norm_sub_le t s]

theorem cross_vertex (q : Plan 2 (2*2)) {i j : Fin (2*2)}
    (hne : i ≠ j) (he : q.vertex i = q.vertex j) : (q.leg i).2 ≠ (q.leg j).2 :=
  fun e => hne (q.leg.injective (Prod.ext he e))

theorem cross_shift_bound {C : ℝ}
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (g h : Fin 4) (i : Fin (2*2)) :
    ‖(crossPlan g h u v).shift i‖ ≤ C := by
  let j : PairLabel 2 := finProdFinEquiv.symm i
  change ‖![u,v] j.1 j.2‖ ≤ C
  refine (norm_le_pi_norm _ _).trans ?_
  rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with e|e
  · rw [e]
    exact hu
  rw [e]
  exact hv

theorem cross_good (R : ℝ) (hδ : 0 < δ)
    (hg : ∀ x, f x ≠ 0 → δ ≤ ‖act g x - act h x‖)
    (hu : ‖u‖ ≤ min 1 (δ/4)) (hv : ‖v‖ ≤ min 1 (δ/4)) :
    ∀ᵐ x ∂configurationVolume R 2, crossWeight f x ≠ 0 →
      (crossPlan g h u v).Good (δ/2) (2*(R+1)) x := by
  let q := crossPlan g h u v
  have hu' := cross_shift_bound hu hv g h
  filter_upwards [ae_independent q R, ae_configuration R 2] with x hi hx
  intro hw i j hij
  have hf (k : Fin 2) : f (x k) ≠ 0 := by
    unfold crossWeight at hw
    fin_cases k
    · exact left_ne_zero_of_mul hw
    exact right_ne_zero_of_mul hw
  have hb (k : Fin (2*2)) : ‖q.loc x k‖ ≤ R+1 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hu' k).trans (min_le_left _ _)))
    rw [act_norm]
    exact hx.2 _
  have hd (he : q.vertex i = q.vertex j) : δ/2 ≤ ‖q.loc x j - q.loc x i‖ := by
    unfold Plan.loc
    refine drift_gap ((hu' j).trans (min_le_right _ _)) ((hu' i).trans (min_le_right _ _)) ?_
    rw [he]
    exact mirror_gap (cross_vertex q hij.symm he.symm) (hg _ (hf _))
  refine ⟨?_, (norm_sub_le _ _).trans ((add_le_add (hb j) (hb i)).trans_eq (two_mul _).symm),hd⟩
  change q.loc x i ≠ q.loc x j
  by_cases he : q.vertex i = q.vertex j
  · exact (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hδ).trans_le (hd he)))).symm
  exact hi i j he

theorem eventually_small {u : ℕ → Shift} (hδ : 0 < δ) (hu : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ‖u n‖ ≤ min 1 (δ/4) :=
  hu.norm.eventually (ge_mem_nhds (by rw [norm_zero]; positivity))

end StressTensor.Orbit
end
