module

public import UniqueCFT.Entropy.Loop.TorqueFlux
public import UniqueCFT.Entropy.Repair.Motion

/-! One-sided limits of the actual site increments, including the
upper and lower tests for a pressure at an unbounded boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ}

def inside (S : Finset Site → ℝ) (B : Set ℂ) (z : ℂ) :=
  ∫ a, lower S (condition B z a) ∂orientation

theorem measurable_inside {X : Type*} [MeasurableSpace X] (S : Finset Site → ℝ)
    {K : X → Set ℂ} (h : MeasurableSet {p : X × ℂ | p.2 ∈ K p.1})
    {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun x => inside S (K x) (f x)) := by
  have hm : Measurable (fun p : X × Circle => lower S (condition (K p.1) (f p.1) p.2)) := by
    apply measurable_lower
    intro i
    have hu : Measurable (fun p : X × Circle => (p.1, f p.1 + rotation p.2 (embed i))) := by
      simp only [rotation_apply]
      exact measurable_fst.prodMk ((hf.comp measurable_fst).add
        ((Circle.measurable_coe.comp measurable_snd).mul_const _))
    exact hu h
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_lower (hm : SiteBound S M) (hb : MeasurableSet B) (z : ℂ) :
    Integrable (fun a => lower S (condition B z a)) orientation := by
  have hu : Measurable (fun a : Circle => lower S (condition B z a)) := by
    apply measurable_lower
    intro i
    have hv : Measurable (fun a : Circle => z + rotation a (embed i)) := by
      simp only [rotation_apply]
      exact measurable_const.add (Circle.measurable_coe.mul_const _)
    exact hv hb
  exact Integrable.of_bound hu.aestronglyMeasurable M (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact lower_bound hm _)

theorem inside_bound (hm : SiteBound S M) (B : Set ℂ) (z : ℂ) :
    |inside S B z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => lower S (condition B z a)) (integrable_const M)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact lower_bound hm _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem inside_antitone (hs : Submodular S) (hm : SiteBound S M)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (h : A ⊆ B) (z : ℂ) :
    inside S B z ≤ inside S A z :=
  integral_mono (integrable_lower hm hb z) (integrable_lower hm ha z)
    fun _ => lower_antitone hs hm (fun _ hi => h hi)

theorem inside_translate (S : Finset Site → ℝ) (d : ℂ)
    (h : ∀ w, w + d ∈ B ↔ w ∈ A) (z : ℂ) :
    inside S B (z+d) = inside S A z := by
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (lower S)
  ext i
  change z + d + rotation a (embed i) ∈ B ↔ z + rotation a (embed i) ∈ A
  rw [add_right_comm,h]

theorem inside_motion (S : Finset Site → ℝ) (b : Circle) (d : ℂ)
    (h : ∀ w, rotation b w + d ∈ B ↔ w ∈ A) (z : ℂ) :
    inside S B (rotation b z + d) = inside S A z := by
  rw [inside,inside,←integral_mul_left_eq_self _ b]
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (lower S)
  ext i
  have he : rotation (b * a) (embed i) = rotation b (rotation a (embed i)) := by
    simp only [rotation_apply,Circle.coe_mul,mul_assoc]
  change rotation b z + d + rotation (b*a) (embed i) ∈ B ↔ z + rotation a (embed i) ∈ A
  rw [he,add_right_comm,←map_add,h]

theorem inside_finite (hs : Submodular S) (hm : SiteBound S M) (hb : Window B) (z : ℂ) :
    inside S B z = Repair.pressure S B z := by
  apply integral_congr_ae
  filter_upwards with a
  exact Represents.finite (A := condition B z a) (K := Repair.environment B a z)
    (fun i => Repair.mem_env hb a z i) hs hm

theorem pressure_inside (hm : SiteBound S M) (hb : MeasurableSet B) (z : ℂ) :
    pressure S B z = (inside S B z - inside S Bᶜ z) / 2 := by
  rw [inside,inside,←integral_sub (integrable_lower hm hb z)
    (integrable_lower hm hb.compl z),←integral_div]
  rfl

variable {ι : Type*} {l : Filter ι} {K : ι → Set ℂ}

theorem tendsto_inside (hs : Submodular S) (hm : SiteBound S M) [l.IsCountablyGenerated]
    (hk : ∀ i, MeasurableSet (K i)) (hlim : ∀ᶠ i in l, K i ⊆ B)
    (he : ∀ z ∈ B, ∀ᶠ i in l, z ∈ K i) (z : ℂ) :
    Tendsto (fun i => inside S (K i) z) l (𝓝 (inside S B z)) := by
  have ht (a : Circle) : Tendsto (fun i => lower S (condition (K i) z a)) l
      (𝓝 (lower S (condition B z a))) := by
    apply tendsto_order.mpr
    constructor
    · exact fun b hb => hlim.mono fun _ h => hb.trans_le
        (lower_antitone hs hm (fun _ hi => h hi))
    intro b hb
    obtain ⟨W,hW⟩ := ((tendsto_lower hs hm (condition B z a)).eventually
      (eventually_lt_nhds hb)).exists
    have hu : ∀ᶠ i in l, observed (condition B z a) W ⊆ observed (condition (K i) z a) W := by
      apply (eventually_all_finset _).mpr
      intro j hj
      obtain ⟨hj,hj'⟩ := (mem_observed _ _ _).mp hj
      exact (he _ hj').mono fun i h => (mem_observed _ _ _).mpr ⟨hj,h⟩
    filter_upwards [hu] with i hi
    have hl := (tendsto_lower hs hm (condition (K i) z a))
    apply lt_of_le_of_lt _ hW
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop W] with U hU
    exact hs.increment_antitone (hi.trans (observed_mono Subset.rfl hU)) (observed_ne _ _)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun i => (integrable_lower hm (hk i) z).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact lower_bound hm _)
    (integrable_const _) (Eventually.of_forall ht)

end UniqueCFT.Entropy.Sweep.TwoSided
end
