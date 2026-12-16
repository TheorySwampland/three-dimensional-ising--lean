module

public import UniqueCFT.Model.Loop.GuardFlex
public import UniqueCFT.Model.Loop.AdmittedJump
public import UniqueCFT.Lattice.Collar.Grow
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! A radial cut is specified at every aperture of a small interval.
The three physical windows and their filled union are independent of
that choice. All quantum and mixed comparisons then hold away from
one countable set of apertures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {r t u a ρ σ : ℝ} {B U V E : Set ℂ} {P Q : LineCut}

structure RadialCut (M : Set ℂ → VonNeumannAlgebra H) (r t u a ρ : ℝ)
    (B U V E : Set ℂ) (P : LineCut) : Prop where
  valid : P.Valid
  regions : P.gate.Regions
  seam : CurveCover P.gate.seam
  base : P.B = B
  left : P.U = U
  right : P.V = V
  profile : ∃ (p : LineCut) (h : p.Bend (lowCut ρ) (highCut a ρ)),
    Radial p r t u ρ ∧ P = p.flex h ∧ IsOpen (p.U ∪ p.V ∪ p.B) ∧
      OffSeam (p.U ∪ p.V ∪ p.B) E
  opening : a < ρ → Opened M r t u a ρ → LineCut.GateOpening M P
  terminal : ∀ (allowed : ℝ → Prop) (accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop),
    allowed ρ → ∀ k < P.gate.count, RegularBridge allowed accept
      (P.gate.base k) (P.gate.piece false k) (P.gate.piece true k)

theorem RadialCut.compare (h : RadialCut M r t u a ρ B U V E P)
    (h' : RadialCut M r t u a σ B U V E Q) (g : Sector t u)
    (ha : 0 < a) (hr : 2*a < r) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a) (hlt : ρ < σ)
    (ho : IsOpen E) (hd : ∀ k ∈ Ioo (0:ℝ) 1, ∀ w ∈ closure E, k • w ∈ E)
    (hx : ∀ w ∈ E, across t u w = 0 → ‖w‖ < r)
    (s : LineCut.State) (hs : s.Fits) (z : ℂ) (hz : z ∈ closure (s.area P.gate.inner)) :
    ((r+ρ)/(r+σ)) • z ∈ interior (closure (s.area Q.gate.inner)) := by
  have hu := (s.region (h'.valid.bounded h'.regions)).isOpen
  obtain ⟨p,hp,h₁,rfl,h₂,h₃⟩ := h.profile
  obtain ⟨q,hq,h₄,rfl,h₅,h₆⟩ := h'.profile
  have he := h₄.state_seam g hq hs h₅ h₆
  rw [he.closure_eq hu (stateArea_open _ _ _ _ _ _ ho _)]
  exact interior_maximal subset_closure (stateArea_open _ _ _ _ _ _ ho _)
    (h₁.grow g hs ha hr hρ hσ hlt hp h₂ h₃ hd hx hz)

variable {ν : CriticalState} {p : NormalizationTest} {v ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p ξ μ}
    {hR : IsWightmanReconstruction μ R}

theorem radial_regular (h : FixedArmLimit hμ hR α v) (g : Sector t u)
    (ha : 0 < a) (hr : 2*a < r) (ho : IsOpen E)
    (hd : ∀ k ∈ Ioo (0:ℝ) 1, ∀ w ∈ closure E, k • w ∈ E)
    (hx : ∀ w ∈ E, across t u w = 0 → ‖w‖ < r)
    (hp : ∀ ρ ∈ levels a, ∃ P, RadialCut (planeNet (completedGround hμ hR).net) r t u a ρ B U V E P)
    (allowed : ℝ → Prop) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ ρ ∈ Ioo a ((1+1/128)*a), ρ ∉ Z → allowed ρ →
      RegularBridge allowed (Gate.Admitted (planeNet (completedGround hμ hR).net)
        (GNS.diagonal hμ hR)) B U V := by
  have hl : a < (1+1/128)*a := by linarith only [ha]
  have : Nonempty LineCut := ⟨(hp a (left_mem_Icc.mpr hl.le)).choose⟩
  choose! F hF using hp
  have hf : ∀ ρ ∈ levels a, 0 < r+ρ := fun _ h => by linarith only [ha,hr,h.1]
  obtain ⟨Z,hZ,he⟩ := h.regular_of_line (P := F) (f := fun ρ => r+ρ)
    (allowed := allowed) hl hf (fun _ h' => (hF _ h').valid) (fun _ h' => (hF _ h').regions)
    (fun s hs _ hρ _ hσ hlt => (hF _ hρ).compare (hF _ hσ) g ha hr hρ hσ hlt ho hd hx s hs)
  refine ⟨_,hZ.union (g.channel_jump hμ hR ha hr),?_⟩
  intro ρ hρ hn hu
  have hq := hF ρ (Ioo_subset_Icc_self hρ)
  have hc : Opened (planeNet (completedGround hμ hR).net) r t u a ρ :=
    by_contra fun h' => hn (.inr ⟨⟨hρ.1,by linarith only [hρ.2,ha]⟩,h'⟩)
  have hd' := he ρ hρ (fun h' => hn (.inl h')) hq.seam (hq.opening hρ.1 hc)
    (hq.terminal allowed _ hu)
  rwa [hq.base,hq.left,hq.right] at hd'

end UniqueCFT.Geometry.Collar.Band
end
