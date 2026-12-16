module

public import UniqueCFT.Lattice.Report.AnnulusHistory
public import UniqueCFT.Lattice.Report.Letter
public import UniqueCFT.Lattice.Report.Translate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Stability of single-cell screening under an arbitrary perturbation
small only in mean over the free critical state. No pointwise closeness
or common lower bound on the perturbed probabilities is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D Filter
open Annulus (core zone)
open Entropy (Pattern readPattern)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {r R t T U V u v a ε δ m C : ℝ} {A : Type} [Fintype A] {F : Sensor A}

/-- The actual local rule on microscopic patterns may depend on the
mesh. Its distance to the fixed field sensor is measured in the vacuum. -/
def StableAt (ν : CriticalState) (p : NormalizationTest) (u V ε δ a : ℝ) (F : Sensor A) : Prop :=
  F.Supported ν p a (core u a) ∧
    ∀ S : Pattern (core u a) → Law A,
      (microscopic ν (core u a)).mean (fun x => (F.rule ν p a (core u a) x).distance (S x)) ≤ δ →
      ∀ i, Forgets ν (core u a) (core V a) (fun σ => (S (readPattern (core u a) σ)).mass i) ε

theorem stableAt_of_loss (hc : 0 < C) (hm : 0 < m)
    (hfloor : ∀ ω i, m ≤ (F.read ω).mass i) (hs : F.Supported ν p a (core u a))
    (hsep : ∀ B, Disjoint B (core V a) →
      Entropy.Transfer.Separates ν.val (core u a) (zone v U a) B ∧
        Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val (zone v U a) B) C)
    (hl : ∀ i, loss (microscopic ν (core u a)) (microscopic ν (zone v U a))
      (F.rule ν p a (core u a)) (kernel ν (core u a) (zone v U a)) i ≤ δ) :
    StableAt ν p u V (4 * C * δ) (δ * m / 4) a F := by
  refine ⟨hs, ?_⟩
  intro S hS i
  have hf : m ≤ ((microscopic ν (core u a)).bind (F.rule ν p a (core u a))).mass i :=
    Law.bind_lower _ _ (fun _ => hfloor _) i
  have h₀ := (stochastic_kernel ν (core u a) (zone v U a)).perturbed_loss _ _ S hm hS i hf
  have h₁ : 4 * (δ * m / 4) / m = δ := by field_simp
  rw [h₁] at h₀
  refine forgets_of_loss ν S i hc hsep ?_
  exact (mul_le_mul_of_nonneg_left (h₀.trans (add_le_add_left (hl i) _))
    (by positivity : 0 ≤ 2 * C)).trans_eq (by ring)

/-- All late cells near the chosen tangent, with universal error
tolerance for perturbing their local report kernel. -/
def Robust (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    (u V ε : ℝ) (F : Sensor A) : Prop :=
  (∃ m > 0, ∀ ω i, m ≤ (F.read ω).mass i) ∧
    ∃ δ > 0, ∀ᶠ a in atField ν p μ, StableAt ν p u V ε δ a F

theorem Letter.robust (hc : 0 < C) (hd : 0 < δ) (hsmall : 4 * C * δ ≤ ε)
    (h : Letter ν p μ u v U δ F)
    (hsep : ∀ᶠ a in atField ν p μ, ∀ B, Disjoint B (core V a) →
      Entropy.Transfer.Separates ν.val (core u a) (zone v U a) B ∧
        Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val (zone v U a) B) C) :
    Robust ν p μ u V ε F := by
  obtain ⟨⟨m, hm, hfloor⟩, hf⟩ := h
  refine ⟨⟨m, hm, hfloor⟩, δ * m / 4, by positivity, ?_⟩
  filter_upwards [hf, hsep] with a ha hh
  have h₀ := stableAt_of_loss hc hm hfloor ha.1 hh ha.2
  exact ⟨ha.1, fun S hS i =>
    (h₀.2 S hS i).mono (Finset.Subset.refl _) (Finset.Subset.refl _) hsmall⟩

theorem exists_robust (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    [NeBot (atField ν p μ)] (hr : 0 < r) (hR : r < R) (hV : R < V) (he : 0 < ε) :
    ∃ u ∈ Set.Icc r R, ∃ (A : Type) (_ : Fintype A) (F : Sensor A), Robust ν p μ u V ε F := by
  obtain ⟨t, ht, ht'⟩ := exists_between hV
  obtain ⟨T, hT, hT'⟩ := exists_between ht'
  obtain ⟨U, hU, hU'⟩ := exists_between hT'
  obtain ⟨C, hC, hsep⟩ := Annulus.exists_history_bound ν (((hr.trans hR).trans ht).trans hT) hU hU'
  have hc := zero_lt_one.trans_le hC
  have hd : 0 < ε / (4 * C) := by positivity
  obtain ⟨u, hu, v, hv, A, hA, F, hf⟩ := exists_letter_atField ν p μ hr hR ht hT hU.le hd
  refine ⟨u, hu, A, hA, F, hf.robust hc hd (mul_div_cancel₀ _ (by positivity)).le ?_⟩
  exact (hsep.filter_mono inf_le_left).mono fun _ hb =>
    hb u v ((hu.2.trans ht.le).trans hT.le) hv.2

end UniqueCFT.Report
end
