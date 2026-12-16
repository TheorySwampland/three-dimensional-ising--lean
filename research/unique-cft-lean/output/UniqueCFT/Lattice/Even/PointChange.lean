module

public import UniqueCFT.Lattice.Even.Cut

/-! Moving just one coordinate of one insertion by an even amount.
At a generic tuple two parallel cuts isolate the selected insertion.
Translating the upper packets at those cuts gives a common tuple against
which both moments can be compared. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ι : Type} [Fintype ι]

private theorem coordinate_margin {x : ι → Point 2} {d : Fin 3}
    (hx : Function.Injective (fun i => x i d)) (a : ι) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, i ≠ a → 3 * r < |x i d - x a d| := by
  have ht : Tendsto (fun r : ℝ => 3 * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul 3
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, i ≠ a → 3 * r < |x i d - x a d| := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i = a
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    · exact (ht.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hi)))).mono
        fun _ hr _ => hr
  exact (eventually_mem_set.mpr self_mem_nhdsWithin |>.and h).exists

omit [Fintype ι] in
private theorem two_cuts_eq {x : ι → Point 2} {d : Fin 3}
    (hx : Function.Injective (fun i => x i d)) {a : ι} {u v : ι → Site} {w : ℤ}
    (hs : ∀ i j, i ≠ a ∨ j ≠ d → u i j = v i j)
    (hw : v a d - u a d = w + w) :
    cutShift (fun i => x i d < x a d) d (2 * w) u =
      cutShift (fun i => x i d ≤ x a d) d (2 * w) v := by
  funext i j
  by_cases hi : i = a
  · subst i
    by_cases hj : j = d
    · subst j
      simp [cutShift]
      omega
    · simp [cutShift, hs a j (Or.inr hj), hj]
  · have hn : x i d ≠ x a d := hx.ne hi
    have he : u i = v i := funext fun j => hs i j (Or.inl hi)
    simp only [cutShift, he, le_iff_lt_or_eq, hn, or_false]

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {x : ι → Point 2} {u v : ℕ → ι → Site}

/-- Equicontinuity at a single coordinate where the limiting projection
is injective. Physical positions can approach the limit from either side. -/
theorem tendsto_point_change (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (a : ι) (d : Fin 3)
    (hx : Function.Injective (fun i => x i d))
    (hu : ∀ i, Tendsto (fun n => latticePoint (mesh n) (u n i)) atTop (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun n => latticePoint (mesh n) (v n i)) atTop (𝓝 (x i)))
    (hs : ∀ n i j, i ≠ a ∨ j ≠ d → u n i j = v n i j)
    (he : ∀ n, Even (v n a d - u n a d)) :
    Tendsto (fun n => indexedDensity ν p (mesh n) (u n) - indexedDensity ν p (mesh n) (v n))
      atTop (𝓝 0) := by
  choose w hw using he
  have hwt : Tendsto (fun n => mesh n * (w n : ℝ)) atTop (𝓝 0) := by
    have hh := ((tendsto_pi_nhds.mp (hv a) d).sub (tendsto_pi_nhds.mp (hu a) d)).div_const 2
    rw [sub_self, zero_div] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    have h : (v n a d : ℝ) - u n a d = (w n : ℝ) + w n := by exact_mod_cast hw n
    change (mesh n * (v n a d : ℝ) - mesh n * u n a d) / 2 = _
    rw [← mul_sub, h]
    ring
  obtain ⟨r, hr, hgap⟩ := coordinate_margin hx a
  have hi : Function.Injective x := fun _ _ h => hx (congrFun h d)
  have hl := tendsto_cut_difference (fun i => x i d < x a d) (ν := ν) hμ hK
    (d := d) (t := x a d - 2*r) hi hr
    (fun i hi => by
      have h := hgap i (fun h => by subst i; exact lt_irrefl _ hi)
      rw [abs_of_neg (sub_neg.mpr hi)] at h
      linarith)
    (fun i hi => by linarith) hu hwt
  have hh := tendsto_cut_difference (fun i => x i d ≤ x a d) (ν := ν) hμ hK
    (d := d) (t := x a d + 2*r) hi hr
    (fun i hi => by linarith)
    (fun i hi => by
      have h := hgap i (fun h => by subst i; exact hi le_rfl)
      rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hi))] at h
      linarith) hv hwt
  have h := hl.sub hh
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [two_cuts_eq hx (hs n) (hw n), sub_sub_sub_cancel_right]

end UniqueCFT.Sampling
end
