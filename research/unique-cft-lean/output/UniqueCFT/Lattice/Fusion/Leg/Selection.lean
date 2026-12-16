module

public import UniqueCFT.Lattice.Fusion.Leg.Bounds
import UniqueCFT.Lattice.Fusion.Leg.Gap
import UniqueCFT.Lattice.Fusion.Leg.Placement
import UniqueCFT.Lattice.Fusion.Leg.Far
import Mathlib.Tactic.Linarith

/-! Simultaneous selection of all ordinary two-point input bounds.
The separation factor may be fixed before the two diverging source
scales are specified. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open Filter

private theorem build {ν : CriticalState} {n m D N L : ℕ} {C ε : ℝ}
    (hC : 432 ≤ C) (hc : ∀ s : ℕ, 0 < s →
      (∑ z ∈ evenShell s, ∑ w ∈ evenShell s, spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * ((evenShell s).card : ℝ)^2)
    (g : LegGap ν L ε) (p : Placement n m D N L ε)
    (hf : ∀ i : Fin N, ∀ z ∈ evenShell (shellRadius n D i),
      Real.sqrt (density ν n) * Real.sqrt (density ν m) / spinCorrelation ν z ≤ ε) :
    LegBounds ν n m D N C ε := by
  have hl := g.cube.pos
  have hd : 0 < D := hl.trans p.gap
  have hs (i : Fin N) := shellRadius_pos p.inner_pos hd i.val
  have hz₀ (i : Fin N) (z : Site) (hz : z ∈ evenShell (shellRadius n D i)) :
      0 < latticeRadius z := (hs i).trans_le (mem_evenShell.mp hz).1
  have huv {u v : Site} (hu : latticeRadius u ≤ 3*n) (hv : m ≤ 2*latticeRadius v) :
      L * latticeRadius u ≤ latticeRadius v := by
    have h := p.direct.trans hv
    exact (Nat.mul_le_mul_left L hu).trans (by omega)
  have hzv {i : Fin N} {z v : Site} (hz : z ∈ evenShell (shellRadius n D i))
      (hv : m ≤ 2*latticeRadius v) : L * latticeRadius z ≤ latticeRadius v := by
    have h := (p.last hz).trans hv
    omega
  have hzw {i j : Fin N} (hij : i < j) {z w : Site}
      (hz : z ∈ evenShell (shellRadius n D i)) (hw : w ∈ evenShell (shellRadius n D j)) :
      L * latticeRadius z ≤ latticeRadius w :=
    (Nat.mul_le_mul_right _ p.gap).trans (evenShell_distance hd hij hz hw)
  refine ⟨p.inner_pos,p.outer_pos,g.cube.shrink p.inner_pos p.outer_pos p.shrink,
    fun i => evenShell_nonempty (hs i),hz₀,fun _ _ hz => p.short hz,
    ?_,?_,?_,?_,hf,?_,?_,fun i => hc _ (hs i),?_,?_,?_⟩
  · intro i z hz u hu
    exact g.start ((Nat.mul_le_mul_left L hu).trans (p.first hz))
  · intro i z hz u hu v hv
    have h₁ := g.shift p.outer_pos hv (hzv hz hv)
    have h₂ := g.shift p.outer_pos hv (huv hu hv)
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁
      ((abs_sub_comm _ _).trans_le h₂)).trans_eq (add_halves ε))
  · intro i z hz
    exact g.cube.fromCube p.inner_pos
      ((Nat.mul_le_mul_left L (by omega : n ≤ 3*n)).trans (p.first hz))
  · intro i z hz
    exact g.cube.toCube p.outer_pos (hz₀ i z hz)
      ((by omega : L * latticeRadius z ≤ 2*(L*latticeRadius z)).trans (p.last hz))
  · intro i j hij z hz w hw
    have h := (abs_le.mp (g.start (hzw hij hz hw))).2
    linarith only [h]
  · intro i j hij z hz w hw
    exact g.reverse (hz₀ i z hz) (hzw hij hz hw)
  · intro u hu v hv
    exact (g.bound p.outer_pos hv (huv hu hv)).trans hC
  · intro v hv
    exact ((div_le_iff₀ (density_pos ν p.outer_pos)).mpr
      (half_density ν p.outer_pos hv)).trans (by linarith only [hC])
  · intro i z hz v hv
    exact (g.bound p.outer_pos hv (hzv hz hv)).trans hC

theorem exists_leg_bounds (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ D : ℕ, 2 ≤ D ∧
      ∀ n m : ℕ → ℕ, Tendsto n atTop atTop →
        Tendsto (fun j => (m j : ℝ) / n j) atTop atTop →
          ∀ᶠ j in atTop, LegBounds ν (n j) (m j) D N C ε := by
  obtain ⟨C,_,hc⟩ := evenShell_average ν
  refine ⟨max 432 C,le_trans (by norm_num : (1:ℝ) ≤ 432) (le_max_left ..),?_⟩
  intro ε hε N
  obtain ⟨L,g⟩ := leg_gap ν hε
  have hl := g.cube.pos
  refine ⟨3*L,by omega,?_⟩
  intro n m hn hr
  filter_upwards [eventually_placement hl N hε hn hr,
    eventually_far ν hε (by omega : 0 < 3*L) N hn hr] with j p hf
  exact build (le_max_left ..) (fun s hs => (hc s hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))) g p hf

end UniqueCFT.Fusion
end
