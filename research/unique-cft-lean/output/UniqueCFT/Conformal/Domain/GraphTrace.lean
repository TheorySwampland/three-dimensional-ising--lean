module

public import UniqueCFT.Conformal.Domain.Cutoff

/-! Analytic continuation in the modular graph norm. Only the original
vector is continued at the outset. Geometric interpolation of bounded
spectral bands constructs the modular component from real-axis estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set
open scoped Topology

section Trace

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem UpperBound.trace {B : ℝ} {F : ℂ → E} (h : UpperBound F B) :
    UpperTrace (fun t : ℝ => F t) :=
  ⟨F, h.hol, h.cont, fun _ => rfl⟩

theorem UpperTrace.add {f g : ℝ → E} (hf : UpperTrace f) (hg : UpperTrace g) :
    UpperTrace (fun t => f t + g t) := by
  obtain ⟨F, hd, hc, he⟩ := hf
  obtain ⟨G, hd', hc', he'⟩ := hg
  exact ⟨fun w => F w + G w, hd.add hd', hc.add hc', fun t => by simp only [he, he']⟩

theorem UpperTrace.pair {f : ℝ → E} {g : ℝ → G} (hf : UpperTrace f) (hg : UpperTrace g) :
    UpperTrace (fun t => (f t, g t)) := by
  obtain ⟨F, hd, hc, he⟩ := hf
  obtain ⟨G, hd', hc', he'⟩ := hg
  exact ⟨fun w => (F w, G w), hd.prodMk hd', hc.prodMk hc', fun t => by simp only [he, he']⟩

end Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {M : ModularAction E} {P : Resolution M}
variable (Q : Split P) (L : ComplexAction M)

theorem tendsto_cutoff {A : ℝ} {x : E} (hx : P.Tail A x) :
    Tendsto (fun n => cutoff Q L n x) atTop (𝓝 (M.J x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (32 * A)
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => dist_nonneg) hx.graph.2 ht

theorem sum_band {A : ℝ} {x : E} (hx : P.Tail A x)
    (hs : Summable (fun n => band Q L n x)) :
    (∑' n, band Q L n x) + cutoff Q L 0 x = M.J x := by
  have hn : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have h := (tendsto_cutoff Q L hx).comp hn
  refine tendsto_nhds_unique (hs.hasSum.tendsto_sum_nat.add_const _) (h.congr ?_)
  intro n
  change cutoff Q L (2 * n) x = (∑ k ∈ Finset.range n,
    (cutoff Q L (2 * (k + 1)) x - cutoff Q L (2 * k) x)) + cutoff Q L 0 x
  rw [Finset.sum_range_sub (fun k => cutoff Q L (2 * k) x), mul_zero, sub_add_cancel]

include Q L

/-- The core continuation theorem. The constant controlling the real-axis
tail may grow arbitrarily with the radius of the translation interval. -/
theorem generator_trace {F : ℂ → E} {B : ℝ} (hb : 0 ≤ B) (hf : UpperBound F B)
    (ht : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ t ∈ Ioo (-R) R, P.Tail A (F t)) :
    UpperTrace (fun t : ℝ => M.J (F t)) := by
  have hs := band_series Q L hb hf ht
  have he (t : ℝ) : (∑' n, band Q L n (F t)) + cutoff Q L 0 (F t) = M.J (F t) := by
    obtain ⟨A, ha⟩ := ht (|t| + 1) (by positivity)
    exact sum_band Q L (ha t (abs_lt.mp (lt_add_one _))) (hs.summable t)
  have h := hs.trace.add (hf.trace.map (cutoff Q L 0))
  simp_rw [he] at h
  exact h

theorem row_trace {F : ℂ → E} {B : ℝ} {H : E → E} (hb : 0 ≤ B)
    (hf : UpperBound F B)
    (ht : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ t ∈ Ioo (-R) R, P.Tail A (F t))
    (he : UpperTrace (fun t : ℝ => H (F t))) :
    UpperTrace (fun t : ℝ => row M H (F t)) :=
  hf.trace.pair ((generator_trace Q L hb hf ht).pair he)

end UniqueCFT.Diamond.Domain
end
