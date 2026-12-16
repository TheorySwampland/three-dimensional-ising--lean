module

public import UniqueCFT.Lattice.Signed.Bounded
public import IsingI.Record.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A sequential estimate gives one scale multiplier valid for
every starting radius, including bounded ones. The only change of
density convention is between m and the edge of the outer shell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter IsingI.BoxHit QFTModel.Ising3D

def UnitShellBound (ν : CriticalState) (n m : ℕ) (K : ℝ) : Prop :=
  ∀ F G H J : SpinConfiguration → ℝ,
    SpinLocal (box n) F → SpinLocal (box n) G →
    SpinLocal (box (3*m) \ box (2*m)) H → SpinLocal (box (3*m) \ box (2*m)) J →
    (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) → (∀ σ, |H σ| ≤ 1) → (∀ σ, |J σ| ≤ 1) →
    |spinDet ν F G H J| ≤ K

variable {ν : CriticalState} {b : ℕ} {ε : ℝ}

theorem BoundedShell.uniform (h : BoundedShell ν) (hb : 2 ≤ b) (he : 0 < ε) :
    ∃ d : ℕ, b ≤ d ∧ ∀ r : ℕ, 0 < r →
      UnitShellBound ν (d*r) (d*(d*r)) (ε * (density ν (d*(d*r)) / density ν (d*r))) := by
  by_contra hn
  let d := fun j : ℕ => j + b
  have hd j : b ≤ d j := Nat.le_add_left _ _
  have hb' : 0 < b := by omega
  have hc (j : ℕ) : ∃ r : ℕ, 0 < r ∧ ¬ UnitShellBound ν (d j * r) (d j * (d j * r))
      (ε * (density ν (d j * (d j * r)) / density ν (d j * r))) := by
    by_contra! hz
    exact hn ⟨d j, hd j, hz⟩
  choose r hr hf using hc
  let n := fun j => d j * r j
  have ht : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j b) tendsto_id
  have hu : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ (hr j)) ht
  have hv : Tendsto (fun j => ((d j * n j : ℕ) : ℝ) / n j) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.comp ht).congr fun j => ?_
    have hn' : 0 < n j := Nat.mul_pos (hb'.trans_le (hd j)) (hr j)
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
    rfl
  obtain ⟨j, hj⟩ := (h ε he n (fun j => d j * n j) hu hv).exists
  exact hf j hj

theorem density_triple (ν : CriticalState) {m : ℕ} (hm : 0 < m) :
    density ν m ≤ 27 * density ν (3*m) := by
  have hs := IsingI.Record.susceptibility_mono ν (show m ≤ 3*m by omega)
  unfold density
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (m : ℝ) ^ 3)).trans_eq ?_
  field_simp
  ring

/-- The two square-root endpoint costs and the middle density
normalize to the uncut ratio. -/
theorem shell_scale_cost (ν : CriticalState) {r n m R : ℕ}
    (hr : 0 < r) (hn : 0 < n) (hm : 0 < m) (hR : 0 < R)
    {C : ℝ} (hc : 0 < C) (he : 0 < ε) :
    (C * Real.sqrt (density ν n / density ν r)) ^ 2 *
      (C * Real.sqrt (density ν R / density ν (3*m))) ^ 2 *
      (ε / (27 * C^4) * (density ν m / density ν n)) ≤
        ε * (density ν R / density ν r) := by
  have hd := density_pos ν hr
  have hf := density_pos ν hn
  have hg := density_pos ν hm
  have hi := density_pos ν hR
  have hj := density_pos ν (show 0 < 3*m by omega)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hf.le hd.le),
    Real.sq_sqrt (div_nonneg hi.le hj.le)]
  have ht : density ν m / (27 * density ν (3*m)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (density_triple ν hm)
  refine le_trans (b := ε * (density ν R / density ν r) *
    (density ν m / (27 * density ν (3*m)))) ?_
    (mul_le_of_le_one_right (by positivity) ht)
  apply le_of_eq
  field_simp

end UniqueCFT.Mixing
end
