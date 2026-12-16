module

public import IsingI.Barrier.Patch
public import IsingI.Harnack.Graph
public import IsingI.Interior.Definition
import IsingI.Harnack.Cut
import IsingI.Interior
import IsingI.Shell.Density
import IsingI.Correction.Cover

/-! A bounded interaction cost for sources on opposite sides of a lattice
shell. Only a fixed multiple of the source radius must be intact. -/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open IsingI.BoxHit

/-- Choose the patch size before the ambient radius. At scale r/n the
interior correlation is strong enough to absorb a fixed magnetization
bound K times the square root of the mean correlation at scale r. -/
private theorem patch_scale (ν : CriticalState) {K c A : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hA : 0 < A)
    (hratio : ∀ s r : ℕ, 0 < s → s ≤ r →
      density ν r ≤ A * ((s : ℝ) / r) * density ν s) :
    ∃ (n : ℕ) (D : ℝ), 0 < n ∧ 0 < D ∧ ∀ r ≥ n,
      D * density ν r ≤ c * density ν (r / n) ∧
      2 * (K * Real.sqrt (density ν r)) <
        Real.sqrt (D * density ν r) * Real.log (3 / 2) := by
  let l := Real.log (3 / 2)
  have hl : 0 < l := Real.log_pos (by norm_num)
  let D := (2 * K / l + 1)^2
  have hD : 0 < D := by unfold D; positivity
  have hbig : 2 * K < Real.sqrt D * l := by
    rw [show Real.sqrt D = 2 * K / l + 1 by exact Real.sqrt_sq (by positivity)]
    rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul]
    exact lt_add_of_pos_right _ hl
  obtain ⟨n, hn⟩ := exists_nat_gt (D * A / c)
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  refine ⟨n, D, hn', hD, fun r hr => ?_⟩
  have hr' : 0 < r := hn'.trans_le hr
  have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hr'
  have hd := density_pos ν hr'
  let s := r / n
  have hs : 0 < s := Nat.div_pos hr hn'
  have hsr : (n : ℝ) * s ≤ r := by exact_mod_cast Nat.mul_div_le r n
  constructor
  · have hcoef : D * A * ((s : ℝ) / r) ≤ c := by
      rw [← mul_div_assoc, div_le_iff₀ hr₀]
      calc
        _ ≤ ((n : ℝ) * c) * s :=
          mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hn).le (Nat.cast_nonneg _)
        _ = c * ((n : ℝ) * s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsr hc.le
    calc
      _ ≤ D * (A * ((s : ℝ) / r) * density ν s) :=
        mul_le_mul_of_nonneg_left (hratio s r hs (Nat.div_le_self r n)) hD.le
      _ = D * A * ((s : ℝ) / r) * density ν s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (density_pos ν hs).le
  · rw [Real.sqrt_mul hD.le, ← mul_assoc, mul_right_comm (Real.sqrt D)]
    exact mul_lt_mul_of_pos_right hbig (Real.sqrt_pos.mpr hd)

/-- The floor in the patch size costs at most a factor two in each
coordinate once the radius exceeds the chosen scale factor. -/
private theorem patch_cover (o : Site) {n r : ℕ} (hn : 0 < n) (hr : n ≤ r) :
    ∃ O : Finset Site, (O.card : ℝ) ≤ 125 * (6 * (n : ℝ))^3 ∧
      ∀ x : Site, latticeRadius (x - o) = 3 * r →
        ∃ p ∈ O, latticeRadius (x - p) ≤ r / n := by
  let s := r / n
  have hs : 0 < s := Nat.div_pos hr hn
  have hsr : s ≤ r := Nat.div_le_self _ _
  obtain ⟨O, hO⟩ := Correction.exists_cover (s := 3 * r) o hs (by omega)
  refine ⟨O, ?_, fun x hx => ?_⟩
  · have hmul : 3 * r ≤ 6 * n * s := by
      have h := Nat.lt_mul_div_succ r hn
      have h₂ : n * (r / n + 1) ≤ n * (2 * s) :=
        Nat.mul_le_mul_left n (by change s + 1 ≤ 2 * s; omega)
      rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc] at h₂
      rw [Nat.mul_assoc]
      omega
    have hreal : ((3 * r : ℕ) : ℝ) ≤ 6 * (n : ℝ) * s := by exact_mod_cast hmul
    apply (mul_le_mul_iff_left₀ (show 0 < (s : ℝ)^3 by positivity)).mp
    calc
      _ ≤ 125 * ((3 * r : ℕ) : ℝ)^3 := hO.2.2
      _ ≤ 125 * (6 * (n : ℝ) * s)^3 := by gcongr
      _ = _ := by rw [mul_pow (6 * (n : ℝ)), mul_assoc]
  · obtain ⟨p, hp, hxp⟩ := hO.2.1 x (Harnack.mem_cube.mpr hx.le)
    exact ⟨p, hp, mem_box_iff_latticeRadius_le.mp hxp⟩

/-- The shell separates the inner source and the exterior field even in
the presence of holes elsewhere in the domain. -/
private theorem grid_separates {T : Finset Site} {o : Site} {r : ℕ} {u v : ↥T → ℝ}
    (hin : ∀ i : ↥T, r < latticeRadius (i.val - o) → u i = 0)
    (hout : ∀ i : ↥T, latticeRadius (i.val - o) ≤ 3 * r → v i = 0) :
    Separates (Harnack.coupling (graph T))
      {i : ↥T | latticeRadius (i.val - o) = 3 * r} u v := by
  refine ⟨{i | latticeRadius (i.val - o) ≤ 3 * r}, ?_, hout, ?_⟩
  · intro i hi
    apply hin i
    simp only [Set.mem_ofPred_eq] at hi
    omega
  · intro x y hx hy hx' _
    simp only [Set.mem_ofPred_eq] at hx hy hx'
    exact Harnack.cut o (3 * r) x y (by omega) (by omega)

/-- A small magnetization on the shell of radius 3r gives a bound on the
interaction pressure uniform in the inner radius and the finite domain. -/
theorem patch_grid (ν : CriticalState) (K : ℝ) (hK : 0 < K) :
    ∃ R L : ℕ, ∃ C : ℝ, ∀ r ≥ R, ∀ (T : Finset Site) (o : Site),
      translate o (box (L * r)) ⊆ T → ∀ u v : ↥T → ℝ, 0 ≤ u → 0 ≤ v →
      (∀ i : ↥T, r < latticeRadius (i.val - o) → u i = 0) →
      (∀ i : ↥T, latticeRadius (i.val - o) ≤ 3 * r → v i = 0) →
      (∀ i : ↥T, latticeRadius (i.val - o) = 3 * r →
        DSS.mean (Harnack.coupling (graph T)) (u + v) i ≤ K * Real.sqrt (density ν r)) →
      P (Harnack.coupling (graph T)) (u + v) - P (Harnack.coupling (graph T)) u -
        P (Harnack.coupling (graph T)) v ≤ C := by
  obtain ⟨L, c, _, hc, hi⟩ := interior_lower ν
  obtain ⟨A, hA, hratio⟩ := Shell.density_ratio ν
  obtain ⟨n, D, hn, hD, hscale⟩ := patch_scale ν hK hc hA hratio
  refine ⟨n, L, 16 * (125 * (6 * (n : ℝ))^3) * K^2 / D, ?_⟩
  intro r hr T o hT u v hu hv hin hout hm
  have hr' := hn.trans_le hr
  have hs := Nat.div_pos hr hn
  have hd := density_pos ν hr'
  obtain ⟨hq, hsmall⟩ := hscale r hr
  obtain ⟨O, hcard, hcov⟩ := patch_cover o hn hr
  let F := {i : ↥T | latticeRadius (i.val - o) = 3 * r}
  let W (p : Site) := {i : ↥T | i ∈ F ∧ latticeRadius (i.val - p) ≤ r / n}
  have hcover : F ⊆ ⋃ p ∈ O, W p := by
    intro i hi'
    obtain ⟨p, hp, hip⟩ := hcov i.val hi'
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hi', hip⟩
  have hbox (x : ↥T) (hx : x ∈ F) : x.val ∈ translate o (box (6 * r)) :=
    Harnack.mem_cube.mpr ((show latticeRadius (x.val - o) = 3 * r from hx).le.trans (by omega))
  have hpair (p) (_ : p ∈ O) (x) (hx : x ∈ W p) (y) (hy : y ∈ W p) :
      D * density ν r ≤ DSS.correlation (Harnack.coupling (graph T)) 0 x y := by
    rw [Harnack.grid_correlation]
    refine hq.trans (hi T o r hr' hT x.val (hbox x hx.1) y.val (hbox y hy.1) _ hs ?_)
    have hdist := Harnack.radius_triangle y.val p x.val
    rw [Harnack.radius_symm p x.val] at hdist
    exact hdist.trans ((Nat.add_le_add hy.2 hx.2).trans (by omega))
  have hcost := patch_bound (Harnack.coupling_nonneg (graph T)) hu hv
    (grid_separates hin hout) hcover hpair hm (mul_pos hD hd) (by positivity) hsmall
  refine hcost.trans ?_
  calc
    _ = 16 * (O.card : ℝ) * K^2 / D := by
      rw [mul_pow, Real.sq_sqrt hd.le]
      field_simp
    _ ≤ _ := by gcongr

end IsingI.Barrier
end
