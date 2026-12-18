module

public import StressTensor.Separation.Rule

/-! First collision. Apply the diagonal coefficient identity to two
different pairings and obtain the highest angular term of every order
for a single nonidentity pairing, in any reflected coordinate plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation
open scoped Topology

variable {Δ τ : ℝ} {s : ℕ → Finset ℝ} {E : MatrixElement} {D X : Set (Point 2)}
    {a b c : Fin 4} {z : Point 2} {t : ℝ}

theorem offset_near (ho : IsOpen X) (hz : z ∈ X) (w : Point 2) (ht : 0 < t)
    {u : ℂ} (hu : u ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, offset z w t ((r : ℂ)*u) ∈ remove X z z := by
  have hd : Continuous (offset z w t) := by unfold offset; fun_prop
  have h₀ : Tendsto (offset z w t) (𝓝 0) (𝓝 z) := by
    simpa [offset] using (hd.continuousAt (x := 0)).tendsto
  have h₁ : Tendsto (fun r : ℝ => (r : ℂ)*u) (𝓝[>] 0) (𝓝 0) := by
    simpa using real_radius.mul_const u
  filter_upwards [(h₀.comp h₁).eventually (ho.mem_nhds hz), self_mem_nhdsWithin] with r hr hrp
  have hn : offset z w t ((r : ℂ)*u) ≠ z := by
    rw [offset, Ne, add_eq_left, smul_eq_zero]
    exact not_or.mpr ⟨ht.ne', plane_ne_zero _ (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (show 0 < r from hrp).ne') hu)⟩
  exact ⟨hr,hn,hn⟩

theorem diagonal_zero (he : Symmetric E) (ho : IsOpen X) (hw : Window X)
    (hp : pairs E X) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hz : z ∈ X) (w : Point 2) (ht : 0 < t) (θ : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      double E a b z w t ((r : ℂ)*wave 1 θ) ((r : ℂ)*wave 1 θ) = 0 := by
  filter_upwards [offset_near ho hz w ht (wave_ne_zero θ)] with r hr
  have h := hp.two hw ha hb hr.1 hz hr.2.1
  rw [orbit_diagonal he ha hb hab] at h
  exact Complex.ofReal_eq_zero.mpr ((mul_eq_zero.mp h).resolve_left (by norm_num))

theorem offset_scale (z w : Point 2) (t : ℝ) (u : ℂ) :
    offset z w t u = z + plane w ((t : ℂ) * u) := by
  rw [offset, ← Complex.real_smul, map_smul]

theorem offset_smooth (z w : Point 2) (t : ℝ) {f : Point 2 → ℂ}
    (hf : AnalyticAt ℝ f z) (m : ℕ) :
    ContDiffAt ℝ m (fun u => f (offset z w t u)) 0 :=
  ContDiffAt.comp 0 (g := f) (f := offset z w t)
    (by simpa [offset] using (hf.contDiffAt : ContDiffAt ℝ m f z))
    (by unfold offset; fun_prop)

theorem offset_top (z w : Point 2) (t : ℝ) {f : Point 2 → ℂ}
    (hf : AnalyticAt ℝ f z) (m : ℕ) :
    topJet m (fun u => f (offset z w t u)) =
      (t : ℂ)^m * topJet m (fun u => f (z + plane w u)) := by
  have hh : ContDiffAt ℝ m (fun u => f (z + plane w u)) 0 := by
    simpa [offset] using offset_smooth z w 1 hf m
  simp_rw [offset_scale]
  exact topJet_scale hh t

theorem Rule.first (h : Rule Δ τ s E D) (htau : τ ≠ 0) (ho : IsOpen X)
    (hw : Window X) (hd : X ⊆ D) (hp : pairs E X)
    (hc : c ≠ 0) (hz : z ∈ X) (w : Point 2) (m : ℕ) (r : ℝ) :
    topJet m (fun u => single E c z (offset z w r u)) = 0 := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := split_nonzero c hc
  obtain ⟨t,ht,he⟩ := (Eventually.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
    (h.expansion a b ha hb hab z (hd hz) w)).exists
  have hh := he.top (diagonal_zero h.symmetric ho hw hp ha hb hab hz w ht) m
  have hf := (h.analytic _ hc z (hd hz)).analytic (hd hz)
  rw [topJet_const_mul (offset_smooth z w t hf m), offset_top z w t hf m] at hh
  have hn := (mul_eq_zero.mp hh).resolve_left (normalization_ne ht htau Δ)
  rw [offset_top z w r hf m, (mul_eq_zero.mp hn).resolve_left
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne')), mul_zero]

end StressTensor.Separation
end
