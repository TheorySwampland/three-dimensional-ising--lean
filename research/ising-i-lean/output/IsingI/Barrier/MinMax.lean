module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import IsingI.Barrier.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.Basic

/-! Maximize the minimum of a continuous family on a box of couplings.
At a positive coordinate the derivative at the unique minimizing field
is nonnegative. Only one-sided variations of that coordinate are needed. -/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open Filter Set
open scoped Topology

open scoped Classical in
/-- Vary the single matrix entry indexed by `(i, j)`. -/
def edge {V : Type*} (i j : V) : V → V → ℝ :=
  fun x y => if x = i ∧ y = j then 1 else 0

/-- If the minimum over a compact set has a maximum from the left at zero,
the derivative there at its unique minimizer is nonnegative. The compact
parameter `u` ranges over all potential mean-value points `t * u`. -/
theorem nonneg_deriv_at_max_min {D : Type*} [TopologicalSpace D] {B : Set D}
    (hBc : IsCompact B) (f d : ℝ → D → ℝ)
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry d))
    (hd' : ∀ c t, HasDerivAt (fun x : ℝ => f x c) (d t c) t)
    {b : D} (hmin : IsMinOn (f 0) B b)
    (hu : ∀ c ∈ B, IsMinOn (f 0) B c → b = c)
    (hmax : ∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ c ∈ B, f t c ≤ f 0 b) : 0 ≤ d 0 b := by
  by_contra! hneg
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ B ×ˢ Icc (0 : ℝ) 1,
      f 0 b < f t z.1 ∨ d (t * z.2) z.1 < 0 := by
    refine (hBc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨c, u⟩ ⟨hc, _⟩
    rcases (hmin hc).eq_or_lt with he | hlt
    · have hmc : IsMinOn (f 0) B c := fun y hy => he.symm.trans_le (hmin hy)
      obtain rfl := hu c hc hmc
      have hcont : Continuous (fun z : ℝ × D × ℝ => d (z.1 * z.2.2) z.2.1) :=
        hd.comp ((continuous_fst.mul continuous_snd.snd).prodMk continuous_snd.fst)
      have h0 : d (0 * u) b < 0 := by simpa using hneg
      exact ((hcont.tendsto (0, b, u)).eventually_lt_const h0).mono fun _ hz => Or.inr hz
    · have hcont : Continuous (fun z : ℝ × D × ℝ => f z.1 z.2.1) :=
        hf.comp (continuous_fst.prodMk continuous_snd.fst)
      exact ((hcont.tendsto (0, c, u)).eventually_const_lt hlt).mono fun _ hz => Or.inl hz
  obtain ⟨t, ht, ht', c, hc, htc⟩ :=
    ((hnear.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
      ((show ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).and hmax)).exists
  have hcont : Continuous (fun x : ℝ => f x c) := hf.comp (.prodMk_left c)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ (fun x => d x c)
    ht' hcont.continuousOn (fun x _ => hd' c x)
  have hu' : s / t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg_of_nonpos hs.2.le ht'.le, (div_le_one_of_neg ht').mpr hs.1.le⟩
  have hds : d s c < 0 := by
    simpa only [mul_div_cancel₀ _ ht'.ne] using
      (ht (c, s / t) ⟨hc, hu'⟩).resolve_left htc.not_gt
  rw [he] at hds
  exact (div_nonneg (sub_nonneg.mpr (htc.trans (hmin hc))) (sub_nonneg.mpr ht'.le)).not_gt hds

variable {V : Type*}

/-- A positive entry can be decreased slightly without leaving the box. -/
private theorem edge_variation {J K : V → V → ℝ} (hK : K ∈ Icc 0 J)
    {i j : V} (hij : 0 < K i j) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), K + t • edge i j ∈ Icc 0 J := by
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hij)] with t ht
  have hentry (x y : V) :
      0 ≤ (K + t • edge i j) x y ∧ (K + t • edge i j) x y ≤ K x y := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edge]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      rw [mul_one]
      exact ⟨neg_le_iff_add_nonneg'.mp ht.1.le, add_le_of_nonpos_right ht.2.le⟩
    · rw [mul_zero, add_zero]
      exact ⟨hK.1 x y, le_rfl⟩
  exact ⟨fun x y => (hentry x y).1, fun x y => (hentry x y).2.trans (hK.2 x y)⟩

/-- A maximizing coupling and its minimizing field. At every positive
entry of the maximizing coupling the coordinate derivative is nonnegative. -/
theorem exists_saddle [Fintype V] {J : V → V → ℝ} (hJ : 0 ≤ J) {B : Set (V → ℝ)}
    (hBc : IsCompact B) (hB : B.Nonempty) (f : (V → V → ℝ) → (V → ℝ) → ℝ)
    (hf : Continuous (Function.uncurry f))
    (hu : ∀ K ∈ Icc 0 J, ∀ b ∈ B, ∀ c ∈ B,
      IsMinOn (f K) B b → IsMinOn (f K) B c → b = c)
    (d : (V → V → ℝ) → (V → ℝ) → V → V → ℝ)
    (hd : ∀ i j, Continuous (fun z : (V → V → ℝ) × (V → ℝ) => d z.1 z.2 i j))
    (hd' : ∀ K b i j t, HasDerivAt (fun x : ℝ => f (K + x • edge i j) b)
      (d (K + t • edge i j) b i j) t) :
    ∃ K ∈ Icc 0 J, ∃ b ∈ B, IsMinOn (f K) B b ∧
      (∀ c ∈ B, IsMinOn (f J) B c → f J c ≤ f K b) ∧
      ∀ i j, 0 < K i j → 0 ≤ d K b i j := by
  have hc (K : V → V → ℝ) : Continuous (f K) := hf.comp (.prodMk_right K)
  have hJ' : J ∈ Icc 0 J := ⟨hJ, le_rfl⟩
  obtain ⟨K, hK, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨J, hJ'⟩
    (hBc.continuous_sInf hf).continuousOn
  obtain ⟨b, hb, heq, hmin⟩ := hBc.exists_sInf_image_eq_and_le hB (hc K).continuousOn
  have hm : IsMinOn (f K) B b := fun _ hx => hmin _ hx
  have hdom (L : V → V → ℝ) (hL : L ∈ Icc 0 J) : ∃ c ∈ B, f L c ≤ f K b := by
    obtain ⟨c, hcb, he⟩ := hBc.exists_sInf_image_eq hB (hc L).continuousOn
    exact ⟨c, hcb, he.symm.trans_le ((hmax hL).trans_eq heq)⟩
  refine ⟨K, hK, b, hb, hm, ?_, ?_⟩
  · intro c _ hmc
    obtain ⟨w, hw, hle⟩ := hdom J hJ'
    exact (hmc hw).trans hle
  intro i j hij
  let L (t : ℝ) := K + t • edge i j
  have hL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hL0 : L 0 = K := by simp [L]
  have hc' : Continuous (fun p : ℝ × (V → ℝ) => (L p.1, p.2)) :=
    (hL.comp continuous_fst).prodMk continuous_snd
  have hs := nonneg_deriv_at_max_min hBc (fun t => f (L t)) (fun t c => d (L t) c i j)
    (hf.comp hc') ((hd i j).comp hc') (fun c t => hd' K c i j t) (b := b)
  rw [hL0] at hs
  exact hs hm (fun c hcb hmc => hu K hK b hb c hcb hm hmc)
    ((edge_variation hK hij).mono fun t ht => hdom (L t) ht)

section Pressure

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable [Fintype V]

private theorem continuous_part :
    Continuous (fun p : (V → V → ℝ) × (V → ℝ) => part p.1 p.2) := by
  unfold part mass hamiltonian
  fun_prop

private theorem continuous_log_part :
    Continuous (fun p : (V → V → ℝ) × (V → ℝ) => Real.log (part p.1 p.2)) :=
  continuous_part.log (fun _ => (part_pos _ _).ne')

theorem continuous_P (J : V → V → ℝ) : Continuous (P J) :=
  (continuous_log_part.comp (.prodMk_right J)).sub continuous_const

private theorem continuous_corr (i j : V) :
    Continuous (fun p : (V → V → ℝ) × (V → ℝ) => correlation p.1 p.2 i j) := by
  unfold correlation average
  apply Continuous.div _ continuous_part (fun _ => (part_pos _ _).ne')
  unfold mass hamiltonian
  fun_prop

private theorem sum_edge (K w : V → V → ℝ) (i j : V) (t : ℝ) :
    (∑ x, ∑ y, (K + t • edge i j) x y * w x y) =
    (∑ x, ∑ y, K x y * w x y) + t * w i j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have hs (x y : V) : t * edge i j x y * w x y =
      if x = i then (if y = j then t * w i j else 0) else 0 := by
    by_cases hx : x = i <;> by_cases hy : y = j <;> simp [edge, hx, hy]
  simp [hs]

private theorem hasDerivAt_log_part_edge (K : V → V → ℝ) (h : V → ℝ) (i j : V) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (part (K + x • edge i j) h))
      (correlation (K + t • edge i j) h i j) t := by
  have hm (σ : V → Bool) : HasDerivAt (fun x : ℝ => mass (K + x • edge i j) h σ)
      (mass (K + t • edge i j) h σ * (sgn (σ i) * sgn (σ j))) t := by
    unfold mass
    apply HasDerivAt.exp
    have he (x : ℝ) : hamiltonian (K + x • edge i j) h σ =
        hamiltonian K h σ + x * (sgn (σ i) * sgn (σ j)) := by
      unfold hamiltonian
      simp only [mul_assoc]
      rw [sum_edge K (fun x y => sgn (σ x) * sgn (σ y)), add_right_comm]
    simp_rw [he]
    exact (((hasDerivAt_id' t).mul_const _).const_add _).congr_deriv (one_mul _)
  have hz : HasDerivAt (fun x : ℝ => part (K + x • edge i j) h)
      (∑ σ, mass (K + t • edge i j) h σ * (sgn (σ i) * sgn (σ j))) t :=
    HasDerivAt.fun_sum fun σ _ => hm σ
  exact hz.log (part_pos _ _).ne'

private theorem hasDerivAt_penalty (K : V → V → ℝ) (i j : V) (ε t : ℝ) :
    HasDerivAt (fun x : ℝ => ε * (∑ u, ∑ v, (K + x • edge i j) u v)) ε t := by
  have hs (x : ℝ) :
      (∑ u, ∑ v, (K + x • edge i j) u v) = (∑ u, ∑ v, K u v) + x := by
    simpa only [mul_one] using sum_edge K (fun _ _ => 1) i j x
  simp_rw [hs]
  exact (((hasDerivAt_id' t).const_add _).const_mul ε).congr_deriv (mul_one _)

/-- The coupling penalty gives a strict margin on the covariance bound
whenever `ε > 0`, while preserving the minimizing fields. -/
theorem exists_pressure_saddle {J : V → V → ℝ} (hJ : 0 ≤ J)
    {B : Set (V → ℝ)} (hBc : IsCompact B) (hB : B.Nonempty)
    (H : V → ℝ) (ε : ℝ)
    (hu : ∀ K ∈ Icc 0 J, ∀ b ∈ B, ∀ c ∈ B,
      IsMinOn (fun x => P K (H - x)) B b → IsMinOn (fun x => P K (H - x)) B c → b = c) :
    ∃ K ∈ Icc 0 J, ∃ b ∈ B, IsMinOn (fun x => P K (H - x)) B b ∧
      (∀ c ∈ B, IsMinOn (fun x => P J (H - x)) B c →
        P J (H - c) - ε * (∑ i, ∑ j, J i j) ≤ P K (H - b) - ε * (∑ i, ∑ j, K i j)) ∧
      ∀ i j, 0 < K i j → ε ≤ correlation K (H - b) i j - correlation K 0 i j := by
  let f (K : V → V → ℝ) (b : V → ℝ) := P K (H - b) - ε * (∑ i, ∑ j, K i j)
  let d (K : V → V → ℝ) (b : V → ℝ) (i j : V) :=
    correlation K (H - b) i j - correlation K 0 i j - ε
  have hfield : Continuous (fun p : (V → V → ℝ) × (V → ℝ) => (p.1, H - p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hzero : Continuous (fun p : (V → V → ℝ) × (V → ℝ) => (p.1, (0 : V → ℝ))) :=
    continuous_fst.prodMk continuous_const
  have hf : Continuous (Function.uncurry f) := by
    have hp : Continuous (fun p : (V → V → ℝ) × (V → ℝ) => ε * (∑ i, ∑ j, p.1 i j)) := by
      fun_prop
    exact ((continuous_log_part.comp hfield).sub (continuous_log_part.comp hzero)).sub hp
  have hd (i j : V) : Continuous (fun p : (V → V → ℝ) × (V → ℝ) => d p.1 p.2 i j) :=
    (((continuous_corr i j).comp hfield).sub ((continuous_corr i j).comp hzero)).sub continuous_const
  have hd' (K b i j t) : HasDerivAt (fun x : ℝ => f (K + x • edge i j) b)
      (d (K + t • edge i j) b i j) t :=
    ((hasDerivAt_log_part_edge K (H - b) i j t).fun_sub
      (hasDerivAt_log_part_edge K 0 i j t)).fun_sub (hasDerivAt_penalty K i j ε t)
  have hmin (K b) : IsMinOn (f K) B b ↔ IsMinOn (fun x => P K (H - x)) B b :=
    ⟨fun h _ hx => (sub_le_sub_iff_right _).mp (h hx),
     fun h _ hx => (sub_le_sub_iff_right _).mpr (h hx)⟩
  obtain ⟨K, hK, b, hb, hm, hmax, hder⟩ := exists_saddle hJ hBc hB f hf
    (fun K hK b hb c hc h1 h2 => hu K hK b hb c hc ((hmin K b).mp h1) ((hmin K c).mp h2))
    d hd hd'
  exact ⟨K, hK, b, hb, (hmin K b).mp hm,
    fun c hc hmc => hmax c hc ((hmin J c).mpr hmc),
    fun i j hij => sub_nonneg.mp (hder i j hij)⟩

end Pressure
end IsingI.Barrier
end
