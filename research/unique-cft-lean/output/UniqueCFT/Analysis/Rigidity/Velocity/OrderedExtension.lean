module

public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedStage
public import UniqueCFT.Analysis.Rigidity.Velocity.Sample
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Uniform ordered rates under any fixed number of successive
extensions. One finite sample per Helly witness suffices, irrespective
of the number of possible future point configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Module

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Rule.{u} E} {S : Set E} {n : ℕ}
    {ι κ : Type u}

def retain (κ : Type u) (S : Set E) (G : Rule.{u} E) (n : ℕ)
    (p : ι → E) (q : κ → S) : Set (ι → E) :=
  basePart '' stage κ S G n (Sum.elim p (fun j => (q j).val))

theorem retain_convex (p : ι → E) (q : κ → S) :
    Convex ℝ (retain κ S G n p q) := by
  rintro _ ⟨V,hV,rfl⟩ _ ⟨W,hW,rfl⟩ a b ha hb he
  exact ⟨_,stage_convex _ hV hW ha hb he,rfl⟩

theorem retain_compact (p : ι → E) (q : κ → S) :
    IsCompact (retain κ S G n p q) :=
  (stage_compact _).image basePart_continuous

variable [Fintype ι] [FiniteDimensional ℝ E]

theorem extend_stage (hS : S.Nonempty)
    (h : ∀ z : ι ⊕ (Fin (finrank ℝ (ι → E) + 1) × κ) → E,
      (∀ i, z i ∈ S) → (stage κ S G n z).Nonempty)
    (p : ι → E) (hp : ∀ i, p i ∈ S) :
    (stage κ S G (n+1) p).Nonempty := by
  let m := finrank ℝ (ι → E) + 1
  let K := retain κ S G n p
  have hf (q : Fin m → κ → S) : ∃ V, ∀ j, V ∈ K (q j) := by
    let z := Sum.elim p (fun jk : Fin m × κ => (q jk.1 jk.2).val)
    have hz : ∀ i, z i ∈ S := by
      rintro (i|⟨j,k⟩)
      · exact hp i
      exact (q j k).property
    obtain ⟨W,hW⟩ := h z hz
    refine ⟨basePart W,fun j => ?_⟩
    let e : ι ⊕ κ → ι ⊕ (Fin m × κ) := Sum.map id (fun k => (j,k))
    have he : z ∘ e = Sum.elim p (fun k => (q j k).val) := by
      funext i
      cases i <;> rfl
    have hv := stage_restrict hW e
    rw [he] at hv
    exact ⟨W ∘ e,hv,rfl⟩
  obtain ⟨V,hV⟩ := helly_sample le_rfl (K := K) (retain_convex p) (retain_compact p) hf
  obtain ⟨x,hx⟩ := hS
  obtain ⟨U,hU,rfl⟩ := hV (fun _ => ⟨x,hx⟩)
  refine ⟨_,?_,mem_iInter.mpr hV⟩
  exact G.restrict (stage_start hU) Sum.inl

theorem stage_extension (κ : Type u) [Fintype κ] (G : ℝ → Rule.{u} E)
    (h : ∀ (J : Type u) [Fintype J], ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ),
      ∀ p : J → E, (∀ i, p i ∈ closedBall 0 r) → ((G C).configs p).Nonempty)
    (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (G C) n p).Nonempty := by
  induction n generalizing ι with
  | zero => exact h ι
  | succ n ih =>
    obtain ⟨C,hC,r,hr,h⟩ := ih (ι := ι ⊕ (Fin (finrank ℝ (ι → E) + 1) × κ))
    exact ⟨C,hC,r,hr,extend_stage (nonempty_closedBall.mpr hr.le) h⟩

def orderedRule (F : E → ℝ) (C ε η : ℝ) : Rule.{u} E where
  configs := orderedJoint F C ε η
  restrict := fun h e => orderedJoint_restrict h e
  convex := orderedJoint_convex F C ε η
  compact := orderedJoint_compact F C ε η

theorem ordered_extension (κ : Type u) [Fintype κ] {F : E → ℝ} {ε η : ℝ}
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (hη : 0 < η) (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ p : ι → E, (∀ i, p i ∈ closedBall 0 r) →
      (stage κ (closedBall 0 r) (orderedRule F C ε η) n p).Nonempty :=
  stage_extension κ (fun C => orderedRule F C ε η)
    (fun J _ => ordered_ball (ι := J) hF hz hn hε hη) n

end UniqueCFT.Rigidity.Velocity
end
