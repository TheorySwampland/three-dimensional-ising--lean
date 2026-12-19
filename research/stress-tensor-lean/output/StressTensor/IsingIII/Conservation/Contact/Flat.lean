module

public import StressTensor.IsingIII.Conservation.Contact.Balance
import Mathlib.Tactic.Abel

/-! # Local constancy and commutation of the weighted charge -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} {S : Set (Point N)} {p z : Point N} {w : Point N → ℝ} {g : Test N}

/-- A change in velocity is necessarily far from every probe, even when
distinct probe regions are translated by different amounts. -/
theorem FlatOn.away (hf : FlatOn (margin m) S w) (hz : z ∈ S) (i : Fin 3)
    (hw : w (p - wrap N (axis i)) ≠ w p) : z ∉ block p (reach m) := by
  intro hb
  have h₁ : p - wrap N (axis i) ∈ block p 1 := by
    refine ⟨0 - axis i, ?_, ?_⟩
    · rw [mem_cube]
      intro k
      have ha := mem_cube.mp (axis_mem i) k
      simp only [Pi.sub_apply, Pi.zero_apply]
      omega
    rw [wrap_sub, wrap_zero, zero_sub, sub_eq_add_neg]
  have hr : reach m + 1 ≤ margin m := by unfold reach length margin; omega
  have ha := block_symm hb
  exact hw ((hf z hz _ (block_mono hr (block_trans ha h₁))).trans
    (hf z hz _ (block_mono (by omega) ha)).symm)

theorem layer_near (t : ZMod N) {j : ℕ} (hj : j < length m) :
    Near m t (t - (m : ZMod N) + j) := by
  apply near_iff_offset.mpr
  refine ⟨(j : ℤ) - m, ?_, ?_⟩
  · unfold length at hj
    omega
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  abel

theorem Uses.avoids (hg : Uses S g) (hf : FlatOn (margin m) S w) (i : Fin 3)
    (hw : w (p - wrap N (axis i)) ≠ w p) :
    Avoids g (p.1 - (m : ZMod N)) (length m) p.2 (reach m) := by
  intro j hj x y hxy
  apply hg
  intro a ha
  apply hxy
  intro he
  apply hf.away ha i hw
  exact block_iff.mpr ⟨near_mono (by unfold reach; omega) (layer_near _ hj), he⟩

theorem FlatOn.on_patch (hf : FlatOn (margin m) S w) {t : ZMod N} {a u : Site N}
    (hu : (t - (m : ZMod N), u) ∈ S) (hs : u ∈ patch a (reach m + 1)) :
    w (t, a) = w (t - (m : ZMod N), u) := by
  apply hf _ hu
  apply block_symm
  have h : Near m t (t - (m : ZMod N)) := ⟨m, le_rfl, Or.inr (by simp)⟩
  exact block_iff.mpr ⟨near_mono (by unfold margin; omega) h,
    patch_mono (by unfold margin reach length; omega) hs⟩

variable [NeZero N] {β : ℝ} {J : Fin 3 → Reading}

/-- In a matrix element changing the observed spin at `u`, every
contributing translate has the same velocity, namely that at the
observed site. Hence the weighted sum vanishes off the diagonal. -/
theorem weighted_entry {A : Site N → Op (Site N)} (hA : ∀ a, Confined (patch a (reach m + 1)) (A a))
    (hs : ∃ c : ℂ, ∑ a, A a = c • (1 : Op (Site N)))
    (hf : FlatOn (margin m) S w) {t : ZMod N} {u : Site N} (hu : (t - (m : ZMod N), u) ∈ S)
    {x y : Cfg (Site N)} (he : x u ≠ y u) :
    (∑ a, (w (t, a) : ℂ) • A a) x y = 0 := by
  obtain ⟨c, hc⟩ := hs
  calc
    _ = (w (t - (m : ZMod N), u) : ℂ) * (∑ a, A a) x y := by
      rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      by_cases h : u ∈ patch a (reach m + 1)
      · rw [hf.on_patch hu h]
      rw [(hA a h).1 x y he, mul_zero, mul_zero]
    _ = 0 := by
      have hne : x ≠ y := fun e => he (congrFun e u)
      rw [hc, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, mul_zero]

def Slice.charge (L : Slice N β) (m : ℕ) (J : Fin 3 → Reading) (w : Point N → ℝ)
    (t : ZMod N) : Op (Site N) :=
  ∑ a, (w (t, a) : ℂ) • L.insert m (J 0) a

theorem Slice.charge_comm (L : Slice N β) (hN : 64 * (m+1) < N)
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J))
    (hg : Uses S g) (hf : FlatOn (margin m) S w) (t : ZMod N) :
    L.push (L.charge m J w t) * layerDiag (g (t - (m : ZMod N))) =
      layerDiag (g (t - (m : ZMod N))) * L.push (L.charge m J w t) := by
  have hA (a : Site N) : Confined (patch a (reach m + 1)) (L.push (L.insert m (J 0) a)) :=
    L.push_confined (by omega) (L.insert_confined (by omega) _ _ _)
  have hs : ∃ c : ℂ, ∑ a, L.push (L.insert m (J 0) a) = c • (1 : Op (Site N)) := by
    rw [← L.push_sum, L.sum_fixed hN hJ hc]
    exact L.sum_scalar hN hJ hc
  ext x y
  rw [layerDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : g (t - (m : ZMod N)) x = g (t - (m : ZMod N)) y
  · rw [he, mul_comm]
  obtain ⟨u, hu, hne⟩ : ∃ u, (t - (m : ZMod N), u) ∈ S ∧ x u ≠ y u := by
    by_contra! h
    exact he (hg _ _ _ h)
  simp only [Slice.charge, L.push_sum, L.push_smul, weighted_entry hA hs hf hu hne,
    zero_mul, mul_zero]

end StressTensor.IsingIII.Conservation.Lattice
