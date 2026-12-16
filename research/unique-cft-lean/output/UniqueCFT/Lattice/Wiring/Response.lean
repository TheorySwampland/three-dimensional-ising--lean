module

public import UniqueCFT.Lattice.Wiring.Arm
public import UniqueCFT.Lattice.Wiring.Separator
import IsingI.Shell
import IsingI.Interior

/-!
# Uniform response to a bounded patch

The inner field may be any nonnegative profile supported on a cube. We
enlarge the cube by a fixed factor before selecting the shell, so the
comparison includes every positive integer radius. No extension of the
domain is needed beyond the indicated buffer.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI WireBound
open IsingI.BoxHit (density)

/-- The profile vanishes off the closed cube. -/
def OnBox {T : Finset Site} (o : Site) (r : ℕ) (h : ↥T → ℝ) : Prop :=
  ∀ i : ↥T, r < latticeRadius (i.val - o) → h i = 0

/-- The profile vanishes on the open cube. -/
def Beyond {T : Finset Site} (o : Site) (r : ℕ) (h : ↥T → ℝ) : Prop :=
  ∀ i : ↥T, latticeRadius (i.val - o) < r → h i = 0

theorem onBox_boxField (t : ℝ) (T : Finset Site) (o : Site) (r : ℕ) :
    OnBox o r (boxField t T o r) :=
  fun _ hi => ite_eq_right fun h => hi.not_ge (mem_cube.mp h)

theorem OnBox.mono {T : Finset Site} {o : Site} {r s : ℕ} {h : ↥T → ℝ}
    (ha : OnBox o r h) (hrs : r ≤ s) : OnBox o s h :=
  fun i hi => ha i (hrs.trans_lt hi)

theorem Beyond.mono {T : Finset Site} {o : Site} {r s : ℕ} {h : ↥T → ℝ}
    (ha : Beyond o s h) (hrs : r ≤ s) : Beyond o r h :=
  fun i hi => ha i (hi.trans_le hrs)

theorem OnBox.exists_majorant {T : Finset Site} {o : Site} {r : ℕ} {h : ↥T → ℝ}
    (ha : OnBox o r h) (hh : 0 ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ h ≤ boxField t T o r := by
  refine ⟨∑ i, h i, Finset.sum_nonneg fun i _ => hh i, fun i => ?_⟩
  unfold boxField
  split
  · exact Finset.single_le_sum (f := h) (fun j _ => hh j) (Finset.mem_univ i)
  · rename_i hi
    exact (ha i (lt_of_not_ge (fun h => hi (mem_cube.mpr h)))).le

/-- Any upper bound for the outer response throughout the inner buffer
controls the separately wired correlation at cost one inverse arm factor. -/
def Response (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o : Site) (r : ℕ), 0 < r → translate o (box (b * r)) ⊆ T →
    ∀ h k : ↥T → ℝ, 0 ≤ h → 0 ≤ k → OnBox o r h → Beyond o (b * r) k →
    ∀ M : ℝ, 0 ≤ M →
    (∀ i : ↥T, latticeRadius (i.val - o) < b * r → mean (Harnack.coupling (graph T)) k i ≤ M) →
    wirePair (Harnack.coupling (graph T)) h k ≤ C / Real.sqrt (density ν r) * M

theorem exists_response (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧ Response ν b C := by
  obtain ⟨K, hK, harm⟩ := exists_arm_density ν
  obtain ⟨L, c, _, hc, hi⟩ := interior_lower ν
  have he := threshold_pos hc
  obtain ⟨k, R, hk, hsmall⟩ := Shell.goodShell ν K (threshold c) hK he
  let a := R+1
  let b := buffer L 0 k
  have ha : 1 ≤ a := Nat.succ_pos R
  have hb : 1 ≤ b := Nat.mul_pos (by omega) hk
  refine ⟨b * a, ((k * a : ℕ) : ℝ)^2 / threshold c, Nat.mul_pos hb ha,
    by positivity, ?_⟩
  intro T o r hr hT f g hf hg hx hy M hM hresp
  rw [mul_assoc] at hT hy hresp
  have hr' : R ≤ a * r := (Nat.le_succ R).trans (Nat.le_mul_of_pos_right a hr)
  have har : r ≤ a * r := Nat.le_mul_of_pos_left r ha
  have hkr : k * (a * r) ≤ b * (a * r) := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left k (by omega : 0 < L+0+2))
  obtain ⟨t, ht, hdom⟩ := (hx.mono har).exists_majorant hf
  obtain ⟨s, hs, hs', hbound⟩ :=
    hsmall _ hr' (harm _ (hr.trans_le har)) t ht T o ((cube_mono o hkr).trans hT)
  have hrs := har.trans_lt hs
  have hs₀ := hr.trans hrs
  have hsb : s < b * (a * r) := (room L 0 hs₀ hs').1
  let u := threshold c * Real.sqrt (density ν s)
  have hu : 0 < u := mul_pos he (Real.sqrt_pos.mpr (BoxHit.density_pos ν hs₀))
  have hw : u * wirePair (Harnack.coupling (graph T)) f g ≤ M := by
    apply wirePair_le_of_sphere (s := s) (o := o) hf hg (hx.mono hrs.le)
      (hy.mono hsb.le) hu hM
    · unfold u
      rw [threshold_eq ν hc hs₀]
      exact shell_lower hi hs₀ hs' hT
    · intro i hi'
      refine (mean_mono _ (Harnack.coupling_nonneg _) _ _ hdom i).trans ?_
      simpa only [mag_of_mem t o _ i.property] using hbound i.val hi'
    · intro i hi'
      exact hresp i (hi'.trans_lt hsb)
  have hw₀ := wirePair_nonneg (Harnack.coupling_nonneg (graph T)) hf hg
  have hden := Real.sqrt_pos.mpr (BoxHit.density_pos ν hr)
  have hs'' : s ≤ k * a * r := by rw [mul_assoc]; exact hs'
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ he]
  calc
    _ ≤ wirePair (Harnack.coupling (graph T)) f g *
          (((k * a : ℕ) : ℝ)^2 * Real.sqrt (density ν s)) * threshold c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (root_density_le ν hr hrs.le hs'') hw₀) he.le
    _ = ((k * a : ℕ) : ℝ)^2 * (u * wirePair (Harnack.coupling (graph T)) f g) :=
      by unfold u; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (sq_nonneg _)

/-- One arbitrary patch and an ordinary site in the same perforated domain. -/
def Single (ν : CriticalState) (b : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset Site) (o : Site) (r : ℕ), 0 < r → translate o (box (b * r)) ⊆ T →
    ∀ h : ↥T → ℝ, 0 ≤ h → OnBox o r h → ∀ i : ↥T, b * r ≤ latticeRadius (i.val - o) →
    mean (Harnack.coupling (graph T)) h i ≤ C / Real.sqrt (density ν r) * G T o i.val

theorem exists_single (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧ Single ν b C := by
  obtain ⟨b, R, C, hb, hC, hleg⟩ := exists_leg ν
  let a := R+1
  have ha : 1 ≤ a := Nat.succ_pos R
  refine ⟨b * a, C * (a : ℝ)^2, Nat.mul_pos hb ha, by positivity, ?_⟩
  intro T o r hr hT h hh hx i hi
  rw [mul_assoc] at hT hi
  have hr' : R ≤ a * r := (Nat.le_succ R).trans (Nat.le_mul_of_pos_right a hr)
  have har : r ≤ a * r := Nat.le_mul_of_pos_left r ha
  obtain ⟨t, ht, hdom⟩ := (hx.mono har).exists_majorant hh
  refine (mean_mono _ (Harnack.coupling_nonneg _) _ _ hdom i).trans ?_
  have hu := (hleg _ hr' t ht).1 T o hT i.val i.property hi
  rw [mag_of_mem t o _ i.property] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (G_nonneg _ _ _))
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (BoxHit.density_pos ν (hr.trans_le har)))
    (Real.sqrt_pos.mpr (BoxHit.density_pos ν hr)), mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_density_le ν hr har le_rfl) hC.le

end UniqueCFT.Wiring
end
