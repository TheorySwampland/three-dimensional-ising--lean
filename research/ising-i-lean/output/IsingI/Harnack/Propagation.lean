module

public import IsingI.Harnack.Scale
public import IsingI.Harnack.Transfer
public import IsingI.Interior.Definition

/-! Propagation from an arbitrary point of the observation cube to
every point of a fixed macroscopic window. All finite-graph hypotheses
refer to the given domain T. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open IsingI.BoxHit

variable {ν : CriticalState} {r L : ℕ} {T : Finset Site} {c K : ℝ} {o y v u : Site}

theorem diameter {x z : Site} {a : ℕ} (hx : latticeRadius (x-o) ≤ a)
    (hz : latticeRadius (z-o) ≤ a) : latticeRadius (z-x) ≤ 2*a := by
  have h := radius_triangle z o x
  rw [radius_symm o x] at h
  omega

theorem in_domain (hL : 6 ≤ L) (hT : translate o (box (L*r)) ⊆ T)
    {x : Site} (hx : latticeRadius (x-o) ≤ 6*r) : x ∈ T :=
  hT (mem_cube.mpr (hx.trans (Nat.mul_le_mul_right r hL)))

/-- Every vertex in the distant window receives a uniform fraction
of the value at v. The radius used for the separating sphere can be
as small as zero. -/
theorem propagate (hL : 6 ≤ L) (hc : 0 < c) (hcomp : InteriorLower ν L c)
    (hscale : ∀ s r : ℕ, 0 < s → s ≤ r →
      (s : ℝ)^2 * density ν s ≤ K * ((r : ℝ)^2 * density ν r))
    (hr : 0 < r) (hT : translate o (box (L*r)) ⊆ T)
    (hy : y ∈ T) (hyo : L*r ≤ latticeRadius (y-o))
    (hv : v ∈ translate o (box r)) (hu : u ∈ window o r) :
    G T y v ≤ (9 * 128 * 27^3 * K / c^3) * G T y u := by
  obtain ⟨z, s, hz, hs, hg, hpeak⟩ := exists_peak hr hv (G T y) (G_nonneg T y)
  have hyz : s < latticeRadius (y-z) := by
    have hy' := (Nat.mul_le_mul_right r hL).trans hyo
    have ht := radius_triangle y z o
    omega
  have hsu : 0 < max 1 s := by omega
  have hsr : max 1 s ≤ r := by omega
  obtain ⟨hu₁, hu₂⟩ := window_radius hu
  have hzi : z ∈ T := in_domain hL hT (by omega)
  have hui := in_domain hL hT hu₂
  have hi (i : Site) (hi : i ∈ sphere T z s) : latticeRadius (i-o) ≤ 2*r :=
    (hpeak i (radius_sphere hi)).1
  have hlow := hcomp T o r hr hT
  refine combine (Nat.cast_pos.mpr hr) hc (density_pos ν hr) (G_nonneg T y u) hg ?_
    (hscale _ _ hsu hsr)
  refine transfer hy hzi hui hyz hc (density_pos ν hsu) (density_pos ν hr) ?_
    (fun i h => (hpeak i (radius_sphere h)).2)
    (fun i h => sphere_upper ν T (radius_sphere h)) ?_ ?_
  · intro i hif j hjf
    have hir := hi i hif
    have hjr := hi j hjf
    have hd := diameter (radius_sphere hif).le (radius_sphere hjf).le
    exact hlow i (mem_cube.mpr (by omega)) j (mem_cube.mpr (by omega)) _ hsu (by omega)
  · intro i hif
    have hir := hi i hif
    have hi' : latticeRadius (i-o) ≤ 6*r := by omega
    exact hlow i (mem_cube.mpr hi') u (mem_cube.mpr hu₂) _ hr
      ((diameter hi' hu₂).trans (by omega))
  · intro i hif
    have hir := hi i hif
    have ht := radius_triangle u i o
    exact outside_upper ν T hr (by omega)

/-- Averaging on the same window and using its correlation row bound
returns control at any prescribed point of the observation cube. -/
theorem from_window (hL : 6 ≤ L) (hc : 0 < c) (hcomp : InteriorLower ν L c)
    (hr : 0 < r) (hT : translate o (box (L*r)) ⊆ T) (hy : y ∈ T)
    {x : Site} (hx : x ∈ translate o (box r)) :
    c^2 * (∑ u ∈ window o r, G T y u) ≤ 54 * G T y x * (r : ℝ)^3 := by
  have hx' := mem_cube.mp hx
  have hx'' : latticeRadius (x-o) ≤ 6*r := by omega
  have hF : window o r ⊆ T := fun _ hu => in_domain hL hT (window_radius hu).2
  refine average hy (in_domain hL hT hx'') hF hc (density_pos ν hr) ?_ ?_
    (by positivity) (fun _ hu => window_row ν T hr hu)
  · intro i hi
    have hir := (window_radius hi).2
    exact hcomp T o r hr hT i (mem_cube.mpr hir) x (mem_cube.mpr hx'') r hr
      ((diameter hir hx'').trans (by omega))
  · intro i hi
    have hir := (window_radius hi).1
    have ht := radius_triangle i x o
    rw [radius_symm i x] at ht
    exact outside_upper ν T hr (by omega)

end IsingI.Harnack
end
