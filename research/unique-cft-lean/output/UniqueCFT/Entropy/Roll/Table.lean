module

public import UniqueCFT.Entropy.Roll.Step

/-! A finite collection of guard pairs suffices on each compact
logarithmic interval. Thresholds for the original lattice are allowed
to depend separately on every physical radius in that collection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry.Collar.Band Geometry.Roll Set Real
open MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M t η δ y c v ε T A B x d : ℝ} {w : ℝ → ℝ}

/-- Smallness is required only after fixing the annulus width, and
then only eventually at each individual starting radius. -/
def Small (S : Finset Site → ℝ) (T : ℕ → ℝ) : Prop :=
  ∀ {t η : ℝ}, t ∈ Ioo (0:ℝ) 1 → 0 < η → -1 < t-η → t+η < 1 → ∀ {d : ℝ}, 0 < d →
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ s > 0, ∀ᶠ j in atTop,
      Curve.reading S (exp (T j)) (base s ((1+x)*s) t η)
        (Geometry.Collar.Band.wing s ((1+x)*s) t η true)
        (Geometry.Collar.Band.wing s ((1+x)*s) t η false) ≤ d*x

theorem table (ht : 0 < t) (hη : 0 < η) (hη' : -1 < t-η) (h₁ : t+η < 1)
    (hδ : 0 < δ) (hd : 16*δ ≤ 1-η-|t|) (hc : 0 < c)
    (hv : 0 < v) (hl : v ≤ δ) (hx : x ∈ Ioc (0:ℝ) (1/4))
    (he : exp (2*x)^2 - 1 ≤ δ*v/2) (hu : 8*(exp (2*x)^2-exp (2*x)*(t+η/2)) ≤ c^2)
    (hs : StripEntropy S M) (hm : Mask (angleMask w) ε) (he' : ε ≤ δ/4)
    (hy : 0 ≤ y) (hy' : 1+y ≤ exp x) (hd' : 0 ≤ d)
    {n : ℕ} (hn : cut A x n = B)
    (hg : ∀ j ∈ Finset.range n, experiment S T (cut A x j) x t η ≤ d*(exp (2*x)-1)) :
    2*δ^3 * (∫ u in A..B, signal S y c (T+u)) ≤
      2*(16*π) * (∫ u in A..(B+1), masked S w v (T+u)) + (4*δ^2*d)*(B-A) := by
  apply Geometry.Roll.chain (signal_integrable hs.site y c T) (masked_integrable hs hm v T)
    (fun _ => angle_nonneg hs hm hv.le (exp_pos _)) (by positivity)
    hx.1 (hx.2.trans (by norm_num)) hn
  intro j hj
  have hi := step ht hη hη' h₁ hδ hd hc hv hl hx he hu hs hm he' hy hy' hd'
    (hg j (Finset.mem_range.mpr hj))
  have hc : cut A x (j+2) = cut A x j + 2*x := by
    rw [cut_succ A x (j+1), cut_succ, add_assoc, ← two_mul]
  rw [hc, cut_succ A x j]
  exact hi

theorem select {T : ℕ → ℝ} (h : Small S T) (hab : A < B)
    (ht : t ∈ Ioo (0:ℝ) 1) (hη : 0 < η) (hη' : -1 < t-η) (h₁ : t+η < 1)
    (hδ : 0 < δ) (hv : 0 < v) (hc : 8*(1-(t+η/2)) < c^2) (hd : 0 < d) :
    ∃ (n : ℕ) (x : ℝ), x ∈ Ioc (0:ℝ) (1/4) ∧ cut A x n = B ∧
      exp (2*x)^2 - 1 ≤ δ*v/2 ∧ 8*(exp (2*x)^2-exp (2*x)*(t+η/2)) ≤ c^2 ∧
      ∀ᶠ j in atTop, ∀ i ∈ Finset.range n,
        experiment S (T j) (cut A x i) x t η ≤ d*(exp (2*x)-1) := by
  have ht' : Tendsto (fun x : ℝ => exp (2*x)-1) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hi : Continuous (fun x : ℝ => exp (2*x)-1) := by fun_prop
    refine ⟨by simpa using (hi.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos two_pos hx))
  obtain ⟨n,x,hx,hxu,hn,⟨he,hu⟩,hh⟩ :=
    mesh hab ((small_steps hδ hv hc).and (ht'.eventually (h ht hη hη' h₁ hd)))
  refine ⟨n,x,⟨hx,hxu⟩,hn,he,hu,(eventually_all_finset _).mpr ?_⟩
  intro i _
  have hm := hh (exp (cut A x i)) (exp_pos _)
  rw [show 1 + (exp (2*x)-1) = exp (2*x) by ring] at hm
  exact hm

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
