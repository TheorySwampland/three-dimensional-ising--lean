module

public import UniqueCFT.Lattice.Report.PanelLimit
public import UniqueCFT.Lattice.Report.Regular
import Mathlib.Tactic.Linarith

/-! Start with trivial reports. Choose each later report after fixing
the previous finite alphabet. No simultaneous bound on the alphabet sizes
or on the smallest atom is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {s t : ℕ → ℝ → Finset Site} {ρ C : ℝ} {m : ℕ}

/-- One observation slot. The comparison retains a full endpoint pair
after resampling the first endpoint at fixed observed output. -/
def Observes (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (s t u : ℝ → Finset Site) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ (A : Type) (_ : Fintype A) (F : Sensor A),
    F.Regular R 0 ∧ ∀ᶠ b in atField ν p μ, F.Supported ν p b (u b) ∧
      (F.realize ν p b (u b)).marginalError ν (s b) (t b) ≤ ε

private theorem chain {X : Type*} {P : ℕ → X → Prop} {D : ℕ → X → X → Prop}
    (h₀ : ∃ x, P 0 x) (h : ∀ j < m, ∀ x, P j x → ∃ y, P (j+1) y ∧ D j x y) :
    ∃ f : ℕ → X, (∀ j ≤ m, P j (f j)) ∧ ∀ j < m, D j (f j) (f (j+1)) := by
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := h₀
    exact ⟨fun _ => x, fun j hj => by rwa [Nat.eq_zero_of_le_zero hj], by simp⟩
  | succ m ih =>
    obtain ⟨f, hf, hg⟩ := ih fun j hj => h j (by omega)
    obtain ⟨y, hy, he⟩ := h m (by omega) _ (hf m le_rfl)
    refine ⟨Function.update f (m+1) y, ?_, ?_⟩
    · intro j hj
      by_cases heq : j = m+1
      · subst j
        simpa using hy
      rw [Function.update_of_ne heq]
      exact hf j (by omega)
    · intro j hj
      rw [Function.update_of_ne hj.ne]
      by_cases heq : j = m
      · subst j
        simpa using he
      rw [Function.update_of_ne (by omega : j+1 ≠ m+1)]
      exact hg j (by omega)

namespace Panel

private def trivialSensor : Sensor Unit where
  read _ := ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩
  continuous _ := continuous_const

private def Fits (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (s t : ℕ → ℝ → Finset Site) (C : ℝ) (u : ℕ → ℝ) (j : ℕ) (F : Panel) : Prop :=
  F.left = s j ∧ F.right = t j ∧ F.inner.Regular (u j) 0 ∧
    ∀ᶠ b in atField ν p μ, F.Valid ν p b C

/-- A finite list of observation slots with any prescribed accuracies
suffices to construct one sensor good for every retained letter. -/
theorem exists_good_of_observations [NeBot (atField ν p μ)] {u v : ℕ → ℝ}
    (hρ : 0 < ρ) (hsmall : ρ < 1) (hc : 0 < C) (hm : 0 < m)
    (hlong : 4 * C ^ 2 ≤ m * ρ ^ 3)
    (hb : ∀ j ≤ m, ∀ᶠ b in atField ν p μ, ∀ z, |kernel ν (s j b) (t j b) z| ≤ C)
    (hi : ∀ j < m, Observes ν p μ (s j) (t j) (s (j+1)) (u (j+1)))
    (ho : ∀ j < m, Observes ν p μ (t j) (s (j+1)) (t (j+1)) (v j)) :
    ∃ j < m, ∃ (A : Type) (_ : Fintype A) (F : Sensor A),
      (∃ c > 0, F.Regular (u j) c) ∧
      ∀ᶠ b in atField ν p μ, F.Supported ν p b (s j b) ∧
        ∀ u, loss (microscopic ν (s j b)) (microscopic ν (t j b))
          (F.rule ν p b (s j b)) (kernel ν (s j b) (t j b)) u ≤ 8 * ρ := by
  have hp : ∀ᶠ b in atField ν p μ, 0 < b :=
    (show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).filter_mono inf_le_left
  have hreg : trivialSensor.Regular (u 0) 0 :=
    ⟨Empty, inferInstance, Empty.elim, fun _ => trivialSensor.read 0,
      fun i => Empty.elim i, fun _ => RegularScalar.const 1,
      fun _ _ => zero_le_one, fun _ => rfl⟩
  have h₀ : ∃ F, Fits ν p μ s t C u 0 F := by
    refine ⟨⟨Unit, Unit, trivialSensor, trivialSensor, s 0, t 0⟩, rfl, rfl, hreg, ?_⟩
    filter_upwards [hp, hb 0 (Nat.zero_le _)] with b hpos hbound
    exact ⟨hpos, fun _ _ _ => rfl, fun _ _ _ => rfl, hbound⟩
  have hs : ∀ j < m, ∀ F, Fits ν p μ s t C u j F →
      ∃ G, Fits ν p μ s t C u (j+1) G ∧
        ∀ᶠ b in atField ν p μ, F.Accurate G ν p b C ρ := by
    intro j hj F hF
    obtain ⟨δ, hd, hδ⟩ := F.exists_precision ν p μ hc hρ
    obtain ⟨A, iA, P, hregP, hP⟩ := hi j hj (δ / 2) (half_pos hd)
    obtain ⟨B, iB, Q, _, hQ⟩ := ho j hj (δ / 2) (half_pos hd)
    let G : Panel := ⟨A, B, P, Q, s (j+1), t (j+1)⟩
    refine ⟨G, ⟨rfl, rfl, hregP, ?_⟩, ?_⟩
    · filter_upwards [hP, hQ, hp, hb (j+1) hj] with b ha hg hpos hbound
      exact ⟨hpos, ha.1, hg.1, hbound⟩
    · filter_upwards [hP, hQ, hδ] with b ha hg hprec
      apply hprec G
      rw [error, hF.1, hF.2.1]
      exact (add_le_add ha.2 hg.2).trans_eq (add_halves δ)
  obtain ⟨H, hH, hstep⟩ := chain h₀ hs
  obtain ⟨j, hj, r, _, he⟩ := exists_good H hρ hsmall hc.le hm hlong
    (fun j hj => (hH j hj).2.2.2) hstep
  refine ⟨j, hj, ↥r.keep, inferInstance, (H j).inner.repair r,
    (hH j hj.le).2.2.1.repair r, ?_⟩
  rw [← (hH j hj.le).1, ← (hH j hj.le).2.1]
  exact he.mono fun _ h => ⟨h.1.inner.repair r, h.2⟩

end Panel
end UniqueCFT.Report
end
