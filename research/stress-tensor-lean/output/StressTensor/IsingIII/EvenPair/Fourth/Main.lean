module

public import StressTensor.IsingIII.EvenPair.Fourth.Geometry
import UniqueCFT.Conformal.Spectrum.Actual

/-! Fourth-region localization. Two independent enclosing wedges
localize the original product. A third wedge contains both disks and
the exterior test. Cyclicity of a compactly contained fourth region
turns a vacuum identity into commutation of bounded operators. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.PulseWord.Algebra (join join_le join_mono le_join_left le_join_right
  commutant_join anti)
open RealTime.Schur (region opposite)
open Generation.Wedge (Lifts)
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Metric Set

/-- The original observable lies in the join for every independent
choice of enclosing wedges. This retains localization of each factor. -/
def WedgePair (R : WightmanFamily 2) (K L : Set ℂ) (A : GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∀ e b f c, planeLift '' K ⊆ region e b → planeLift '' L ⊆ region f c →
    A ∈ join (Edge.localAlg R (region e b)) (Edge.localAlg R (region f c))

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {z : ℝ → NormalizationFactor} {Δ : ℝ}
    {P A B C A₁ A₂ : GNS.space R →L[ℂ] GNS.space R} {K L S : Set ℂ}

theorem WedgePair.of_mul (h₁ : WedgeLocal R K A₁) (h₂ : WedgeLocal R L A₂) :
    WedgePair R K L (A₁ * A₂) :=
  fun e b f c hk hl => mul_mem (le_join_left _ _ (h₁ e b hk)) (le_join_right _ _ (h₂ f c hl))

theorem WedgePair.of_join {M N : VonNeumannAlgebra (GNS.space R)}
    (hm : ∀ X ∈ M, WedgeLocal R K X) (hn : ∀ X ∈ N, WedgeLocal R L X)
    (ha : A ∈ join M N) : WedgePair R K L A := by
  intro e b f c hk hl
  exact join_mono (show M ≤ Edge.localAlg R (region e b) from fun _ h => hm _ h _ _ hk)
    (show N ≤ Edge.localAlg R (region f c) from fun _ h => hn _ h _ _ hl) ha

theorem WedgePair.localize (ha : WedgePair R K L A) : WedgeLocal R (K ∪ L) A := by
  intro e b h
  have hh := ha e b e b ((image_mono subset_union_left).trans h)
    ((image_mono subset_union_right).trans h)
  exact (join_le.mpr ⟨le_rfl, le_rfl⟩) hh

variable (h : IsMagneticCFTLimit ν z μ R Δ)
    (hP : IsSelfAdjoint P) (hv : P (GNS.vacuum R) = GNS.vacuum R) (hL : Lifts R P)
include h hP hv hL

theorem Fourth.Layout.commutes (a : Fourth.Layout K L S) (hs : IsCompact S)
    (ha : WedgePair R K L A) (hc : B * P = P * B) (hb : ∀ x, B (P x) = P (A (P x)))
    (hB : WedgeLocal R (K ∪ L) B) (hC : WedgeLocal R S C) : Commute B C := by
  obtain ⟨p, hp⟩ := a.far
  have ho := ((RealTime.Schur.open_opposite a.e a.b).inter
    (RealTime.Schur.open_opposite a.f a.c)).inter (RealTime.Schur.open_opposite a.g a.d)
  obtain ⟨T, ht, hi, hsub⟩ := exists_compact_subset ho hp
  have hcy := Modular.Bisognano.cyclic_localAlg (Wick.actualPair h.2.1.reconstruction)
    isOpen_interior (show (interior T).Nonempty from ⟨p, hi⟩)
  have hfar : Edge.localAlg R (interior T) ≤ (Edge.localAlg R (region a.g a.d)).commutant := by
    rw [RealTime.Schur.duality h]
    exact Edge.localAlg_mono R fun _ hx => (hsub (interior_subset hx)).2
  have hnear : Edge.localAlg R (region a.g a.d) ≤ (Edge.localAlg R (interior T)).commutant := by
    simpa only [VonNeumannAlgebra.commutant_commutant] using anti hfar
  refine Fourth.commute_of_exchange hcy (hnear (hB _ _ ((image_mono subset_union_left).trans a.outer)))
    (hnear (hC _ _ ((image_mono subset_union_right).trans a.outer))) ?_
  intro D hD
  obtain ⟨Y, _, he, hy, hY⟩ := hL (D * C) (T ∪ planeLift '' S)
    (ht.union (hs.image continuous_planeLift)) (fun e b hK =>
      mul_mem (Edge.localAlg_mono R (interior_subset.trans (subset_union_left.trans hK)) hD)
        (hC e b (subset_union_right.trans hK)))
  apply Fourth.vacuum_exchange hP hv hc hb he hy
  have hmem : Y ∈ (join (Edge.localAlg R (region a.e a.b))
      (Edge.localAlg R (region a.f a.c))).commutant := by
    rw [commutant_join, RealTime.Schur.duality h, RealTime.Schur.duality h,
      RealTime.Separate.opposite_eq, RealTime.Separate.opposite_eq]
    constructor
    · apply hY
      rw [← RealTime.Separate.opposite_eq]
      exact union_subset (fun _ hx => (hsub hx).1.1) (fun _ hx => (a.test hx).1)
    · apply hY
      rw [← RealTime.Separate.opposite_eq]
      exact union_subset (fun _ hx => (hsub hx).1.2) (fun _ hx => (a.test hx).2)
  exact VonNeumannAlgebra.mem_commutant_iff.mp hmem _ (ha _ _ _ _ a.left a.right)

section Disks

variable {x y q : ℂ} {r s : ℝ}

/-- The size of the exterior test depends only on the three centers
and the first two radii. -/
theorem fourth_commute_of_pair (ha : WedgePair R (closedBall x r) (closedBall y s) A)
    (hc : B * P = P * B) (hb : ∀ v, B (P v) = P (A (P v)))
    (hB : WedgeLocal R (closedBall x r ∪ closedBall y s) B)
    (hq : q ∉ closedBall x r ∪ closedBall y s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C, WedgeLocal R (closedBall q δ) C → Commute B C := by
  obtain ⟨δ, hδ, ⟨d⟩⟩ := Fourth.layout hq
  exact ⟨δ, hδ, fun _ hC =>
    Fourth.Layout.commutes h hP hv hL d (isCompact_closedBall _ _) ha hc hb hB hC⟩

theorem fourth_commute (h₁ : WedgeLocal R (closedBall x r) A₁)
    (h₂ : WedgeLocal R (closedBall y s) A₂)
    (hc : B * P = P * B) (hb : ∀ v, B (P v) = P ((A₁ * A₂) (P v)))
    (hB : WedgeLocal R (closedBall x r ∪ closedBall y s) B)
    (hq : q ∉ closedBall x r ∪ closedBall y s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C, WedgeLocal R (closedBall q δ) C → Commute B C :=
  fourth_commute_of_pair h hP hv hL (WedgePair.of_mul h₁ h₂) hc hb hB hq

theorem fourth_lift_of_pair (ha : WedgePair R (closedBall x r) (closedBall y s) A) :
    ∃ B : GNS.space R →L[ℂ] GNS.space R, ‖B‖ ≤ ‖A‖ ∧ B * P = P * B ∧
      (∀ v, B (P v) = P (A (P v))) ∧ WedgeLocal R (closedBall x r ∪ closedBall y s) B ∧
      ∀ q ∉ closedBall x r ∪ closedBall y s, ∃ δ : ℝ, 0 < δ ∧
        ∀ C, WedgeLocal R (closedBall q δ) C → Commute B C := by
  have hk := ((isCompact_closedBall x r).union (isCompact_closedBall y s)).image
    continuous_planeLift
  obtain ⟨B, hn, hc, hb, hB⟩ := hL A _ hk ha.localize
  exact ⟨B, hn, hc, hb, hB, fun _ hq => fourth_commute_of_pair h hP hv hL ha hc hb hB hq⟩

/-- A single lift of the two factors commutes with all sufficiently
small exterior disks, including disks between the original centers. -/
theorem fourth_lift (h₁ : WedgeLocal R (closedBall x r) A₁)
    (h₂ : WedgeLocal R (closedBall y s) A₂) :
    ∃ B : GNS.space R →L[ℂ] GNS.space R, ‖B‖ ≤ ‖A₁ * A₂‖ ∧ B * P = P * B ∧
      (∀ v, B (P v) = P ((A₁ * A₂) (P v))) ∧ WedgeLocal R (closedBall x r ∪ closedBall y s) B ∧
      ∀ q ∉ closedBall x r ∪ closedBall y s, ∃ δ : ℝ, 0 < δ ∧
        ∀ C, WedgeLocal R (closedBall q δ) C → Commute B C :=
  fourth_lift_of_pair h hP hv hL (WedgePair.of_mul h₁ h₂)

end Disks
end StressTensor.IsingIII.EvenPair
end
