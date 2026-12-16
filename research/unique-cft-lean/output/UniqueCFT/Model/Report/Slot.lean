module

public import UniqueCFT.Model.Report.Grid
public import UniqueCFT.Lattice.Report.Automatic

/-! On a neighborhood of any actual magnetic tangent one may iterate
one fixed block rule with one fixed calibration formula. The orbit
also runs outside this neighborhood and uses a fallback rule there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n d : ℕ} {x : LawProfile} {r : ℝ}

/-- The same slot is admissible at every sufficiently large width
whose true magnetic profile lies in the neighborhood. -/
theorem Protocol.local_slot (P : Protocol ν p) (hx : x ∈ clusterSet (magneticOrbit ν p)) :
    ∃ (i : P.menu.I) (V : Set LawProfile), IsOpen V ∧ x ∈ V ∧
      ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m : ℝ)) ∈ V → P.applicable m i := by
  obtain ⟨a,μ,hμ,rfl⟩ := mem_clusterSet_magneticOrbit_iff.mp hx
  obtain ⟨i,hi⟩ := P.menu.tangent μ (tendsto_atField hμ).neBot
  rw [atField_eq_profile, eventually_inf] at hi
  obtain ⟨S,hS,_,⟨U,hU,hsub⟩,h⟩ := hi
  obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp hU
  have ht : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨i,V,ho,hv,?_⟩
  filter_upwards [eventually_gt_atTop 0, ht.eventually P.ring, ht.eventually hS]
    with m hm hr hs hmem
  rw [magneticOrbit, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hm)] at hmem
  exact ⟨hm,hr m (inv_mul_cancel₀ (by positivity)),h _ ⟨hs,hsub (hV hmem)⟩⟩

def Orbit.Prioritizes (O : Orbit P s n) (i : P.menu.I) : Prop :=
  ∀ k, P.applicable (scale s n (k+1)) i → (O.state (k+1)).slot = i

/-- The gain and the slot choice are independent decisions. -/
theorem Protocol.Ready.prioritize {δ : ℝ} (h : P.Ready n δ) (W : Allowed P s)
    (gain : ∀ m, Allowed P m → ℝ)
    (hg : ∀ m, ∀ U : Allowed P m, |gain m U / U.referenceGain n - 1| ≤ δ)
    (i : P.menu.I) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ (∀ k, O.gain k = gain _ (O.state k)) ∧
      O.Prioritizes i := by
  have he (m : ℕ) (hm : 0 < m) : ∃ j, P.applicable (m*n) j ∧ (P.applicable (m*n) i → j = i) := by
    by_cases hi : P.applicable (m*n) i
    · exact ⟨i,hi,fun _ => rfl⟩
    obtain ⟨j,hj⟩ := h.available m hm
    exact ⟨j,hj,fun h => (hi h).elim⟩
  choose j hj heq using he
  let O := h.run gain hg j hj W
  refine ⟨O,rfl,fun _ => rfl,fun k ha => ?_⟩
  exact heq _ (O.state k).pos ha

theorem Protocol.Ready.prioritize_reference {δ : ℝ} (h : P.Ready n δ) (W : Allowed P s)
    (i : P.menu.I) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ (∀ k, O.gain k = (O.state k).referenceGain n) ∧
      O.Prioritizes i := by
  refine h.prioritize W (fun _ U => U.referenceGain n) ?_ i
  intro m U
  rw [div_self (h.positive m U).ne', sub_self, abs_zero]
  exact h.tolerance.le

theorem Protocol.Certified.prioritize (C : P.Certified d n) (W : Allowed P s)
    (a : P.menu.A) (i : P.menu.I) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ O.Automatic d a ∧ O.Prioritizes i :=
  C.ready.prioritize W (fun _ V => V.automatic d n a) (fun m V => C.close m V a) i

/-- On every confined segment the image slot is fixed. A single
threshold on the first time handles segments of unbounded length. -/
def Orbit.UsesOn (O : Orbit P s n) (hn : 1 < n) (i : P.menu.I) (V : Set LawProfile) : Prop :=
  ∃ T : ℝ, ∀ j k, T ≤ (O.grid hn).time j →
    (O.grid hn).Confined (magneticOrbit ν p) V j (k+1) → (O.state (j+k+1)).slot = i

theorem Orbit.Prioritizes.uses {O : Orbit P s n} {i : P.menu.I} (hp : O.Prioritizes i)
    (hn : 1 < n) {V : Set LawProfile}
    (h : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m : ℝ)) ∈ V → P.applicable m i) :
    O.UsesOn hn i V := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨Real.log ((M:ℝ)+1),?_⟩
  intro j k ht hc
  apply hp
  have hl := (O.grid hn).time_le_shift j (k+1)
  rw [O.shift_eq, ← Nat.add_assoc] at hl
  have hm : M ≤ scale s n (j+k+1) := by
    have ho := ht.trans hl
    rw [O.time_eq] at ho
    have hle := (Real.log_le_log_iff (by positivity)
      (Nat.cast_pos.mpr (O.state (j+k+1)).pos)).mp ho
    exact Nat.cast_le.mp ((le_add_of_nonneg_right zero_le_one).trans hle)
  apply hM _ hm
  have hh := hc _ (Set.right_mem_Icc.mpr ((O.grid hn).time_le_shift j (k+1)))
  rwa [O.shift_eq, ← Nat.add_assoc, O.time_eq] at hh

/-- Neither the open set nor the active recipe depends on the block
ratio. The construction works at all sufficiently large ratios. -/
theorem Protocol.local_orbits (P : Protocol ν p) (hx : x ∈ clusterSet (magneticOrbit ν p))
    (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (i : P.menu.I) (V : Set LawProfile) (d : ℕ), IsOpen V ∧ x ∈ V ∧ 2 ≤ d ∧
      ∀ᶠ n in atTop, ∃ (hn : 1 < n) (_ : P.Certified d n), ∀ᶠ s in atTop,
        ∀ a : P.menu.A, ∃ O : Orbit P s n, O.Automatic d a ∧ O.UsesOn hn i V := by
  obtain ⟨i,V,ho,hV,hi⟩ := P.local_slot hx
  obtain ⟨d,hd,h⟩ := P.eventually_certified hr hf
  refine ⟨i,V,d,ho,hV,hd,?_⟩
  filter_upwards [eventually_gt_atTop 1,h] with n hn hC
  obtain ⟨C⟩ := hC
  refine ⟨hn,C,?_⟩
  filter_upwards [P.late] with s hs a
  obtain ⟨j,hj⟩ := hs
  obtain ⟨O,_,ha,hb⟩ := C.prioritize (Allowed.initial hj) a i
  exact ⟨O,ha,hb.uses hn hi⟩

end UniqueCFT.Report
end
