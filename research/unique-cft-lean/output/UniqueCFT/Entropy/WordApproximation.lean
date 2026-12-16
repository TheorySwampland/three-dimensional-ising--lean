module

public import UniqueCFT.Entropy.WordStrong
public import UniqueCFT.Entropy.WordConditional

/-! Uniformly bounded strong-star approximation is stable under products.
This produces a star algebra of approximable operators for a varying
sequence of test algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {a b : H →L[ℂ] H}

/-- Strong-star approximation with a bound uniform in the sequence. -/
def Approx (S : ℕ → VonNeumannAlgebra H) (a : H →L[ℂ] H) : Prop :=
  ∃ (f : ℕ → H →L[ℂ] H) (K : ℝ), (∀ n, f n ∈ S n) ∧ (∀ n, ‖f n‖ ≤ K) ∧
    ∀ v : H, Tendsto (fun n => f n v) atTop (𝓝 (a v)) ∧
      Tendsto (fun n => (star (f n)) v) atTop (𝓝 ((star a) v))

namespace Approx

theorem constant (h : ∀ n, a ∈ S n) : Approx S a :=
  ⟨fun _ => a, ‖a‖, h, fun _ => le_rfl, fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩

theorem add (ha : Approx S a) (hb : Approx S b) : Approx S (a + b) := by
  obtain ⟨f, K, hf, hk, hfa⟩ := ha
  obtain ⟨g, L, hg, hl, hgb⟩ := hb
  refine ⟨fun n => f n + g n, K + L, fun n => add_mem (hf n) (hg n),
    fun n => (norm_add_le _ _).trans (add_le_add (hk n) (hl n)), ?_⟩
  intro v
  exact ⟨(hfa v).1.add (hgb v).1, by
    simp only [star_add]
    exact (hfa v).2.add (hgb v).2⟩

theorem adjoint (ha : Approx S a) : Approx S (star a) := by
  obtain ⟨f, K, hf, hk, hfa⟩ := ha
  refine ⟨fun n => star (f n), K, fun n => star_mem (hf n),
    fun n => (ContinuousLinearMap.adjoint.norm_map (f n)).le.trans (hk n), ?_⟩
  exact fun v => ⟨(hfa v).2, by simp only [star_star]; exact (hfa v).1⟩

omit [CompleteSpace H] in
theorem product_tendsto {f g : ℕ → H →L[ℂ] H} {K : ℝ} (hk : ∀ n, ‖f n‖ ≤ K)
    (hf : ∀ v : H, Tendsto (fun n => f n v) atTop (𝓝 (a v)))
    (hg : ∀ v : H, Tendsto (fun n => g n v) atTop (𝓝 (b v))) (v : H) :
    Tendsto (fun n => (f n * g n) v) atTop (𝓝 ((a*b) v)) := by
  have he : Tendsto (fun n => f n (g n v - b v)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (f n).le_of_opNorm_le (hk n) (g n v - b v))
    simpa using ((hg v).sub_const (b v)).norm.const_mul K
  simpa only [map_sub, sub_add_cancel, zero_add, mul_apply_eq_comp] using he.add (hf (b v))

theorem mul (ha : Approx S a) (hb : Approx S b) : Approx S (a * b) := by
  obtain ⟨f, K, hf, hk, hfa⟩ := ha
  obtain ⟨g, L, hg, hl, hgb⟩ := hb
  have hk₀ : 0 ≤ K := (norm_nonneg _).trans (hk 0)
  refine ⟨fun n => f n * g n, K * L, fun n => mul_mem (hf n) (hg n),
    fun n => (norm_mul_le _ _).trans (mul_le_mul (hk n) (hl n) (norm_nonneg _) hk₀), ?_⟩
  intro v
  refine ⟨product_tendsto hk (fun u => (hfa u).1) (fun u => (hgb u).1) v, ?_⟩
  simp only [star_mul]
  exact product_tendsto (f := fun n => star (g n)) (g := fun n => star (f n))
    (K := L) (fun n => (ContinuousLinearMap.adjoint.norm_map (g n)).le.trans (hl n))
    (fun u => (hgb u).2) (fun u => (hfa u).2) v

end Approx

def limits (S : ℕ → VonNeumannAlgebra H) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {a | Approx S a}
  mul_mem' := Approx.mul
  add_mem' := Approx.add
  star_mem' := Approx.adjoint
  algebraMap_mem' r := Approx.constant (fun n => (S n).toStarSubalgebra.algebraMap_mem r)

theorem Approx.graph_tendsto (ha : Approx S a) (Ω : H) :
    ∃ f : ℕ → H →L[ℂ] H, (∀ n, f n ∈ S n) ∧
      Tendsto (fun n => Double.graph Ω (f n)) atTop (𝓝 (Double.graph Ω a)) := by
  obtain ⟨f, _, hf, _, he⟩ := ha
  exact ⟨f, hf, ((WithLp.prod_continuous_toLp 2 H H).tendsto _).comp
    ((he Ω).1.prodMk_nhds (he Ω).2)⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
