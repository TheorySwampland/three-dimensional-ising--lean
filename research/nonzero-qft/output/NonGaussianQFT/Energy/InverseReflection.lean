module

public import NonGaussianQFT.Energy.Form
public import NonGaussianQFT.Energy.Reflection
import Mathlib.Algebra.QuadraticDiscriminant

/-! Reflection of the variational inverse covariance. An even trial source
can be split into its two reflected halves by dividing the fixed layer equally.
The odd trial built from the same halves has a smaller covariance penalty.
Only the potential must be supported strictly away from the plane. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

theorem dot_mirror_left (i : Fin 3) (u v : Profile) :
    dot (mirror i u) v = dot u (mirror i v) := by
  simpa only [mirror_mirror] using dot_mirror i u (mirror i v)

theorem dot_mirror_eq_zero (i : Fin 3) (u v : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) (hv : ∀ x ∈ v.support, 0 < x i) :
    dot u (mirror i v) = 0 := by
  rw [dot_eq]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hneg : reflectSite i x i ≤ 0 := by simpa [reflectSite_apply] using hu x hx
  have hz : reflectSite i x ∉ v.support := fun h => hneg.not_gt (hv _ h)
  rw [mirror_apply, Finsupp.notMem_support_iff.mp hz, mul_zero]

/-- The splitting of an even vector assigns half the middle layer to each side. -/
private theorem even_half (i : Fin 3) (p : Profile) (hp : mirror i p = p) :
    ∃ u : Profile, (∀ x ∈ u.support, 0 ≤ x i) ∧ u + mirror i u = p := by
  let u := (1 / 2 : ℝ) • (p.filter (fun x => 0 ≤ x i) + p.filter (fun x => 0 < x i))
  refine ⟨u, ?_, ?_⟩
  · intro x hx
    by_contra! h
    exact Finsupp.mem_support_iff.mp hx (by simp [u, h.not_ge, h.not_gt])
  · ext x
    have he : p (reflectSite i x) = p x := by rw [← mirror_apply, hp]
    have hi : reflectSite i x i = -x i := by simp [reflectSite_apply]
    rw [Finsupp.add_apply, mirror_apply]
    simp only [u, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.filter_apply, he, hi, smul_eq_mul]
    split_ifs <;> first | omega | ring

/-- Odd vectors vanish on the middle layer and are determined by the open side. -/
private theorem odd_half (i : Fin 3) (p : Profile) (hp : mirror i p = -p) :
    ∃ u : Profile, (∀ x ∈ u.support, 0 < x i) ∧ u - mirror i u = p := by
  refine ⟨p.filter (fun x => 0 < x i), ?_, ?_⟩
  · intro x hx
    rw [Finsupp.support_filter] at hx
    exact (Finset.mem_filter.mp hx).2
  · ext x
    have he : p (reflectSite i x) = -p x := by rw [← mirror_apply, hp, Finsupp.neg_apply]
    have hi : reflectSite i x i = -x i := by simp [reflectSite_apply]
    rw [Finsupp.sub_apply, mirror_apply, Finsupp.filter_apply, Finsupp.filter_apply, hi, he]
    rcases lt_trichotomy (x i) 0 with hx | hx | hx
    · simp [hx, hx.le.not_gt]
    · have hfix : reflectSite i x = x := by simp [reflectSite_apply, hx]
      rw [hfix] at he
      simp only [hx, neg_zero, lt_self_iff_false, ite_false, sub_zero]
      linarith only [he]
    · simp [hx, hx.le.not_gt]

/-- Averaging two equally paired trials of equal covariance can only improve
their common objective. The discarded difference has nonnegative covariance. -/
private theorem trial_average_le (ν : CriticalState) (f g v : Profile)
    (hd : dot g v = dot f v) (hc : cov ν g g = cov ν f f) :
    let p := (1 / 2 : ℝ) • (f + g)
    2 * dot f v - cov ν f f ≤ 2 * dot p v - cov ν p p := by
  have h := cov_nonneg ν (f - g)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hd, hc] at h ⊢
  linarith only [h]

private theorem dot_odd (i : Fin 3) (u v : Profile)
    (hu : ∀ x ∈ u.support, 0 ≤ x i) (hv : ∀ x ∈ v.support, 0 < x i) :
    2 * dot (u - mirror i u) (v - mirror i v) = 4 * dot u v := by
  simp only [map_sub, LinearMap.sub_apply, dot_mirror_left,
    dot_mirror_eq_zero i u v hu hv, mirror_mirror]
  ring

namespace HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

/-- Reflection positivity of the covariance makes even potentials cheaper
than odd ones. This comparison is made one trial source at a time. -/
theorem energy_add_mirror_le (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) :
    energy ν (v + mirror i v) ≤ energy ν (v - mirror i v) := by
  apply h.energy_le
  intro f
  have hd : dot (mirror i f) (v + mirror i v) = dot f (v + mirror i v) := by
    rw [dot_mirror_left, map_add, mirror_mirror, add_comm]
  refine (trial_average_le ν f (mirror i f) _ hd (cov_mirror ν i f f)).trans ?_
  let p := (1 / 2 : ℝ) • (f + mirror i f)
  have hp : mirror i p = p := by simp only [p, map_smul, map_add, mirror_mirror, add_comm f]
  obtain ⟨u, hu, he⟩ := even_half i p hp
  change 2 * dot p (v + mirror i v) - cov ν p p ≤ _
  rw [← he]
  refine le_trans ?_ (h.le_energy (u - mirror i u) _)
  rw [dot_odd i u v hu hv]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    dot_mirror_left, dot_mirror_eq_zero i u v hu hv, mirror_mirror,
    cov_symm ν (mirror i u) u]
  linarith only [cov_mirror_nonneg ν i u hu]

theorem cross_mirror_nonpos (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) : cross ν v (mirror i v) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.energy_add_mirror_le i v hv)) (by norm_num)

theorem neg_cross_mirror_nonneg (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) : 0 ≤ -cross ν v (mirror i v) :=
  neg_nonneg.mpr (h.cross_mirror_nonpos i v hv)

/-- Cauchy–Schwarz for the negative reflected inverse covariance. -/
theorem cross_mirror_sq_le (i : Fin 3) (u v : Profile)
    (hu : ∀ x ∈ u.support, 0 < x i) (hv : ∀ x ∈ v.support, 0 < x i) :
    cross ν u (mirror i v) ^ 2 ≤ cross ν u (mirror i u) * cross ν v (mirror i v) := by
  have hsym : cross ν v (mirror i u) = cross ν u (mirror i v) := by
    rw [h.cross_symm, ← cross_mirror ν i (mirror i u) v, mirror_mirror]
  have hn (t : ℝ) :
      0 ≤ -cross ν u (mirror i u) * (t * t) + (-2 * cross ν u (mirror i v)) * t +
        -cross ν v (mirror i v) := by
    have hs (x : Site) (hx : x ∈ (t • u + v).support) : 0 < x i := by
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with htu | htv
      · exact hu x (Finsupp.support_smul htu)
      · exact hv x htv
    have hp := h.neg_cross_mirror_nonneg i (t • u + v) hs
    simp only [map_add, map_smul, h.cross_add_left, h.cross_add_right, h.cross_smul_left,
      h.cross_smul_right, hsym] at hp
    linarith only [hp]
  have hd := discrim_le_zero hn
  unfold discrim at hd
  linarith only [hd]

/-- To bound an odd potential, it suffices to test odd sources determined
by a profile on the strictly positive half-space. -/
theorem energy_sub_mirror_le (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) {C : ℝ}
    (hC : ∀ u : Profile, (∀ x ∈ u.support, 0 < x i) →
      4 * dot u v - cov ν (u - mirror i u) (u - mirror i u) ≤ C) :
    energy ν (v - mirror i v) ≤ C := by
  apply h.energy_le
  intro f
  have hd : dot (-mirror i f) (v - mirror i v) = dot f (v - mirror i v) := by
    rw [map_neg, LinearMap.neg_apply, dot_mirror_left, map_sub, mirror_mirror,
      ← neg_sub v, map_neg, neg_neg]
  have hc : cov ν (-mirror i f) (-mirror i f) = cov ν f f := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg, cov_mirror]
  refine (trial_average_le ν f (-mirror i f) _ hd hc).trans ?_
  let p := (1 / 2 : ℝ) • (f + -mirror i f)
  have hp : mirror i p = -p := by
    simp only [p, map_smul, map_add, map_neg, mirror_mirror, ← smul_neg]
    rw [neg_add_rev, neg_neg]
  obtain ⟨u, hu, he⟩ := odd_half i p hp
  change 2 * dot p (v - mirror i v) - cov ν p p ≤ _
  rw [← he, dot_odd i u v (fun x hx => (hu x hx).le) hv]
  exact hC u hu

/-- Every odd source gives an admissible lower bound. -/
theorem le_energy_sub_mirror (i : Fin 3) (u v : Profile)
    (hu : ∀ x ∈ u.support, 0 < x i) (hv : ∀ x ∈ v.support, 0 < x i) :
    4 * dot u v - cov ν (u - mirror i u) (u - mirror i u) ≤ energy ν (v - mirror i v) := by
  rw [← dot_odd i u v (fun x hx => (hu x hx).le) hv]
  exact h.le_energy _ _

/-- The odd variational problem uses only finitely supported sources in the
open half-space. No existence of a maximizing source is assumed. -/
theorem energy_sub_mirror_eq_iSup (i : Fin 3) (v : Profile)
    (hv : ∀ x ∈ v.support, 0 < x i) :
    energy ν (v - mirror i v) =
      ⨆ u : {u : Profile // ∀ x ∈ u.support, 0 < x i},
        4 * dot u.val v - cov ν (u.val - mirror i u.val) (u.val - mirror i u.val) := by
  let P := {u : Profile // ∀ x ∈ u.support, 0 < x i}
  let F (u : P) := 4 * dot u.val v - cov ν (u.val - mirror i u.val) (u.val - mirror i u.val)
  have hF (u : P) : F u ≤ energy ν (v - mirror i v) :=
    h.le_energy_sub_mirror i u.val v u.property hv
  have hb : BddAbove (Set.range F) := ⟨energy ν (v - mirror i v), by
    rintro _ ⟨u, rfl⟩
    exact hF u⟩
  have : Nonempty P := ⟨⟨0, by simp⟩⟩
  exact le_antisymm (h.energy_sub_mirror_le i v hv fun u hu => le_ciSup hb ⟨u, hu⟩)
    (ciSup_le hF)

end HasEnergyBound
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
