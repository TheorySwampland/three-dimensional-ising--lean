module

public import StressTensor.Agreement.Expansion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Riemann convergence on one realized sequence. A moving-site limit on
every subsequence gives the compact bound needed for dominated convergence.
The nearest-site cells are those already used for the full mixed table,
specialized here to zero remaining magnetic site indices. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Window

open MeasureTheory Filter QFTInfra.Foundation StressTensor.Agreement
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {a : ℕ → ℝ} {F : ℕ → Site → ℝ} {G : Point 2 → ℝ} {S : Set (Point 2)}

def Along (a : ℕ → ℝ) (F : ℕ → Site → ℝ) (G : Point 2 → ℝ) : Prop :=
  ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ (x : Point 2) (o : ℕ → Site),
    Tendsto (fun j => latticePoint (a (s j)) (o j)) atTop (𝓝 x) →
    Tendsto (fun j => F (s j) (o j)) atTop (𝓝 (G x))

theorem Along.bounded (h : Along a F G) (hs : IsCompact S) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ y : Site, latticePoint (a j) y ∈ S → ‖F j y‖ ≤ C := by
  by_contra hn
  have bad (n : ℕ) : ∃ j ≥ n, ∃ y : Site, latticePoint (a j) y ∈ S ∧ (n : ℝ) < ‖F j y‖ := by
    by_contra hh
    refine hn ⟨n, ?_⟩
    filter_upwards [eventually_ge_atTop n] with j hj y hy
    exact le_of_not_gt fun he => hh ⟨j,hj,y,hy,he⟩
  choose s hge o ho hu using bad
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨x,_,t,hm,hx⟩ := hs.tendsto_subseq ho
  have hl := h (s ∘ t) (ht.comp hm.tendsto_atTop) x (o ∘ t) hx
  obtain ⟨j,hj,hj'⟩ := ((hl.norm.eventually_lt_const (lt_add_one _)).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm.tendsto_atTop |>.eventually
      (eventually_ge_atTop (‖G x‖ + 1)))).exists
  exact (hu (t j)).not_ge (hj.le.trans hj')

private theorem measure_empty_tuple :
    volume (Set.univ : Set (Config 2 0)) = 1 := by
  rw [volume_pi,Measure.pi_univ]
  simp

private theorem integrate_table {b : ℝ} (hb : 0 < b) (u : Site → ℝ)
    (hf : ∃ s : Finset Site, ∀ y ∉ s, u y = 0) :
    Integrable (fun p : Position 0 => u (roundSite b p.1)) volume ∧
    (∫ p : Position 0, u (roundSite b p.1)) = ∑' y, b^3 * u y := by
  classical
  obtain ⟨s,hs⟩ := hf
  let i : Site → Node 0 := fun y => (y,0)
  have hi : Function.Injective i := fun _ _ he => congrArg Prod.fst he
  have he : ∀ r ∉ s.image i, u r.1 = 0 := by
    intro r hr
    exact hs _ fun hy => hr (Finset.mem_image.mpr
      ⟨r.1,hy,Prod.ext rfl (Subsingleton.elim _ _)⟩)
  obtain ⟨hm,ht⟩ := integral_select hb (fun r : Node 0 => u r.1) _ he
  rw [Finset.sum_image (fun _ _ _ _ h => hi h)] at ht
  refine ⟨hm, ?_⟩
  rw [tsum_eq_sum (s := s) (fun y hy => by rw [hs y hy,mul_zero])]
  simpa only [pow_zero, mul_one, select, i] using ht

theorem Along.integral (h : Along a F G) (ha : IsVanishingMesh a)
    (hs : IsCompact S) (hf : ∀ j y, latticePoint (a j) y ∉ S → F j y = 0)
    (hfin : ∀ j, ∃ s : Finset Site, ∀ y ∉ s, F j y = 0) :
    Tendsto (fun j => ∑' y, (a j)^3 * F j y) atTop (𝓝 (∫ x, G x)) := by
  obtain ⟨C,hC⟩ := h.bounded hs
  obtain ⟨R,hR⟩ := hs.isBounded.exists_norm_le
  let E := Metric.closedBall (0 : Point 2) (R+1) ×ˢ (Set.univ : Set (Config 2 0))
  have hm : MeasurableSet E := measurableSet_closedBall.prod MeasurableSet.univ
  have he : volume E ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_empty_tuple,mul_one]
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : Integrable (E.indicator (fun _ => max C 0)) volume :=
    (integrableOn_const he).integrable_indicator hm
  let U (j : ℕ) (p : Position 0) := F j (roundSite (a j) p.1)
  have hm' (j) : Integrable (U j) volume :=
    (integrate_table (ha.1 j) _ (hfin j)).1
  have hb : ∀ᶠ j in atTop, ∀ᵐ p ∂volume, ‖U j p‖ ≤ E.indicator (fun _ => max C 0) p := by
    filter_upwards [hC,ha.2.eventually_le_const zero_lt_one] with j hj ha'
    refine Eventually.of_forall fun p => ?_
    let y := roundSite (a j) p.1
    by_cases hy : latticePoint (a j) y ∈ S
    · have hp : p ∈ E := by
        refine ⟨?_,Set.mem_univ _⟩
        rw [Metric.mem_closedBall,dist_zero_right]
        have h₀ : ‖latticePoint (a j) y - p.1‖ ≤ a j / 2 :=
          (norm_fst_le (locate (a j) (select (a j) p) - p)).trans (locate_bound (ha.1 j) p)
        have h₁ := norm_le_norm_sub_add p.1 (latticePoint (a j) y)
        rw [norm_sub_rev] at h₁
        linarith only [h₀,h₁,hR _ hy,ha']
      rw [Set.indicator_of_mem hp]
      exact (hj y hy).trans (le_max_left _ _)
    change ‖F j y‖ ≤ _
    rw [hf j y hy,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  have ht : ∀ᵐ p : Position 0 ∂volume, Tendsto (fun j => U j p) atTop (𝓝 (G p.1)) := by
    have hmesh : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.2,Eventually.of_forall ha.1⟩
    exact Eventually.of_forall fun p => h id tendsto_id p.1 (fun j => roundSite (a j) p.1)
      (((locate_tendsto p).comp hmesh).fst_nhds)
  have hl := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun j => (hm' j).aestronglyMeasurable) hb hi ht
  have hz : (∫ p : Position 0, G p.1) = ∫ x, G x := by
    rw [Measure.volume_eq_prod, integral_fun_fst,Measure.real,measure_empty_tuple,
      ENNReal.toReal_one,one_smul]
  rw [hz] at hl
  exact hl.congr fun j => (integrate_table (ha.1 j) _ (hfin j)).2

end StressTensor.Lower.Window
end
