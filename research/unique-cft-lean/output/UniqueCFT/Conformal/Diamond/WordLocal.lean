module

public import UniqueCFT.Conformal.Diamond.GNSWindow
import Mathlib.Tactic.Module

/-! Assembly of the domain hypotheses for a finite GNS word. Each test
or partial word can have its own threshold radius. Finiteness gives
one tail on which all required local identities hold together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Set E} {H A B : E → E} {M : ModularAction E}

theorem EnergyBound.combination (ha : EnergyBound D H A) (hb : EnergyBound D H B) (s t : ℝ) :
    EnergyBound D H (fun x => s • A x - t • B x) := by
  obtain ⟨C, hc⟩ := ha
  obtain ⟨F, hf⟩ := hb
  refine ⟨‖s‖ * C + ‖t‖ * F, fun x hx y hy => ?_⟩
  rw [show s • A x - t • B x - (s • A y - t • B y) =
    s • (A x - A y) - t • (B x - B y) by module]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc _ hx _ hy) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hf _ hx _ hy) (norm_nonneg _))

theorem ModularAction.Commutes.combination (ha : M.Commutes A) (hb : M.Commutes B)
    (s t : ℝ) : M.Commutes (fun x => s • A x - t • B x) := by
  intro Y hY
  dsimp only
  rw [ha _ hY, hb _ hY, map_sub, map_smul, map_smul]

variable {R : WightmanFamily 2} {n : ℕ}

/-- Inputs on each individual compact test and each fixed partial word.
The action is only prescribed on the dense cyclic domain. -/
structure GNSDomain (R : WightmanFamily 2) (A : RealTest → GNS.space R → GNS.space R)
    (M : ℝ → ModularAction (GNS.space R)) (H : GNS.space R → GNS.space R)
    (D : Set (GNS.space R)) : Prop where
  acts : GNS.Acts R A
  vacuum : ∀ᶠ r in atTop, (M r).Ω = GNS.vacuum R
  group : ∀ᶠ r in atTop, (M r).GroupLaw
  energy : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) → EnergyBound D H (A f)
  field : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∀ᶠ r in atTop, (M r).Commutes (A f) ∧ (M r).Symmetric (A f)
  graph : ∀ u : List RealTest, (∀ f ∈ u, HasCompactSupport (f : Point 2 → ℝ)) →
    ∀ᶠ r in atTop, (M r).GraphApprox H D (GNS.vector R u)

variable {A : RealTest → GNS.space R → GNS.space R}
    {M : ℝ → ModularAction (GNS.space R)} {H : GNS.space R → GNS.space R}
    {D : Set (GNS.space R)} {f g : Fin n → RealTest}

theorem compact_timeTest {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (timeTest f : Point 2 → ℝ) := by
  rw [funext (timeTest_apply f)]
  exact (LocalTest.shiftDerivative ⟨f.smooth', hf⟩ time).2

/-- Simultaneous graph control and commutation for one actual product
and all its single-insertion variations. -/
theorem GNSDomain.wordDomain (h : GNSDomain R A M H D)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ i, HasCompactSupport (g i : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, WordDomain (gnsWord h.acts f)
      (radiusVariation (fun i => A (timeTest (f i))) (fun i => A (g i)) r) (M r) H D := by
  have ho (a : RealTest) (ha : a ∈ List.ofFn f) : HasCompactSupport (a : Point 2 → ℝ) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hf i
  have hl (i : Fin (n+1)) := h.graph (GNS.leftWord f i)
    (fun a ha => ho a (List.mem_of_mem_take (List.mem_reverse.mp ha)))
  have hr (i : Fin (n+1)) := h.graph (GNS.rightWord f i)
    (fun a ha => ho a (List.mem_of_mem_drop ha))
  filter_upwards [h.vacuum, eventually_all.mpr hl, eventually_all.mpr hr,
    eventually_all.mpr (fun i => h.field _ (hf i)),
    eventually_all.mpr (fun i => h.field _ (compact_timeTest (hf i))),
    eventually_all.mpr (fun i => h.field _ (hg i))] with r hv h₁ h₂ ha ht hb
  exact ⟨hv.symm, h₁, h₂, fun i => (ha i).1,
    fun i => (ht i).1.combination (hb i).1 _ _, fun i => (ha i).2,
    fun i => h.energy _ (hf i),
    fun i => (h.energy _ (compact_timeTest (hf i))).combination (h.energy _ (hg i)) _ _⟩

end UniqueCFT.Diamond
end
