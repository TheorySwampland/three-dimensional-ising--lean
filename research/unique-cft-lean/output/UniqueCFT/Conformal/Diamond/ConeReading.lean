module

public import UniqueCFT.Conformal.Diamond.CompletedProbe
public import UniqueCFT.Analysis.Modular.Logarithm.Domain
public import UniqueCFT.Analysis.Modular.Logarithm.Monotone
import Mathlib.Tactic.Linarith

/-! Monotonicity and continuity from inside for scalar readings along
either family of diamonds with one fixed vertex. The other vertex may
approach its limit by any continuous nested motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular Domain GNS.Spectrum Filter Set MeasureTheory
open UniqueCFT.Modular.Logarithm
open scoped Topology Real InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) {L t ρ s : ℝ} (hL : 0 ≤ L)

theorem completed_axis_core {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l : Filter ℝ} {a : ℝ} (hl : l ≤ 𝓝 a) :
    CoreFor (eventual (fun u => completed hμ hR (f u) (g u)) l)
      (completed hμ hR (f a) (g a)) := by
  apply LocalLower.core (P := (completedGround hμ hR).net)
    _ (nullFrame.isOpenMap _ (isOpen_region _ _))
  rintro _ ⟨x,hx,rfl⟩
  have ho : IsOpen {z : ℝ × Point 2 | z.2 ∈ region (f z.1) (g z.1)} :=
    (isOpen_cone.preimage (continuous_snd.sub
      ((hf.comp continuous_fst).smul continuous_const))).inter
      (isOpen_cone.preimage (((hf.add hg).comp continuous_fst).smul
        continuous_const |>.sub continuous_snd))
  obtain ⟨U,V,hu,ha,hv,hx',hv'⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds
    (show (a,x) ∈ {z : ℝ × Point 2 | z.2 ∈ region (f z.1) (g z.1)} from hx))
  refine ⟨_,nullFrame.isOpenMap _ hv,mem_image_of_mem _ hx',?_⟩
  filter_upwards [hl (hu.mem_nhds ha)] with u hu'
  exact completed_mono hμ hR fun y hy => hv' (show (u,y) ∈ U ×ˢ V from ⟨hu',hy⟩)

variable (hr : 2*ρ ≤ L) (ht : t ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hr ht hA

theorem probe_integral (T : ℝ) {a : ℝ} (ha : L < a) :
    let x := (timeHeat R).T t (A (GNS.vacuum R))
    let S := completedLine hμ hR hL T a ha
    IntegrableOn (gap S x) (Ioi 0) ∧
      lineReading (completedLine hμ hR hL) x T a = entropy S x / (2 * π) := by
  have hx := completed_common hμ hR hL hr ht T a ha
    (show (timeHeat R).T t (A (GNS.vacuum R)) ∈ completedProbes hμ hR ρ t from ⟨A,hA,rfl⟩)
  have hd := hasDerivAt_energy _ hx
  refine ⟨integrable_gap_of_derivative (S := completedLine hμ hR hL T a ha) hd, ?_⟩
  rw [lineReading, dite_eq_left ha]
  exact energy_formula (S := completedLine hμ hR hL T a ha) hd

theorem probe_axis {f : ℝ → ℝ} (hf : Continuous f)
    (hf₀ : Antitone f) (hf₁ : Monotone (fun a => f a + a)) (hs : L < s) :
    let w := lineReading (completedLine hμ hR hL) ((timeHeat R).T t (A (GNS.vacuum R)))
    MonotoneOn (fun a => w (f a) a) (Ici s) ∧
      ∀ a ∈ Ici s, ContinuousWithinAt (fun u => w (f u) u) (Icc s a) a := by
  have hi {u v} (hu : u ≤ v) : completed hμ hR (f u) u ≤ completed hμ hR (f v) v :=
    completed_inclusion hμ hR (hf₀ hu) (hf₁ hu)
  have hp (u : ℝ) (hu : s ≤ u) := probe_integral hμ hR hL hr ht hA (f u) (hs.trans_le hu)
  dsimp only
  constructor
  · intro u hu v hv huv
    dsimp only
    rw [(hp u hu).2,(hp v hv).2]
    exact div_le_div_of_nonneg_right
      (entropy_mono (S₀ := completedLine hμ hR hL (f u) u (hs.trans_le hu))
        (S₁ := completedLine hμ hR hL (f v) v (hs.trans_le hv))
        (localSpace_mono (hi huv) (GNS.vacuum R)) (hp u hu).1 (hp v hv).1) (by positivity)
  intro a ha
  change s ≤ a at ha
  let r (u : ℝ) := max s u
  let l := 𝓝[Icc s a] a
  let D u := completedLine hμ hR hL (f (r u)) (r u) (hs.trans_le (le_max_left _ _))
  have hc : Continuous r := continuous_const.max continuous_id
  have hl : ∀ᶠ u in l, u ∈ Icc s a := self_mem_nhdsWithin
  have hn : ∀ᶠ u in l, completed hμ hR (f (r u)) (r u) ≤ completed hμ hR (f a) a :=
    hl.mono fun _ hu => hi (max_le ha hu.2)
  have hk := completed_axis_core hμ hR (hf.comp hc) hc (show l ≤ 𝓝 a from nhdsWithin_le_nhds)
  simp only [Function.comp_apply, show r a = a from max_eq_right ha] at hk
  have hstrong : StrongOp (fun i => transform (D i)) l
      (transform (completedLine hμ hR hL (f a) a (hs.trans_le ha))) :=
    nested_compression hk hn _
  have he := entropy_tendsto hstrong
    (S₀ := completedLine hμ hR hL (f s) s hs)
    (S₁ := completedLine hμ hR hL (f a) a (hs.trans_le ha))
    (Eventually.of_forall fun u => localSpace_mono (hi (show s ≤ r u from le_max_left _ _)) _)
    (hn.mono fun _ hu => localSpace_mono hu _) (hp s le_rfl).1 (hp a ha).1
  change Tendsto _ l _
  dsimp only
  rw [(hp a ha).2]
  refine (he.div_const _).congr' ?_
  filter_upwards [hl] with u hu
  have hh := (hp (r u) (le_max_left _ _)).2
  rw [← hh, show r u = u from max_eq_right hu.1]

theorem probe_left (T : ℝ) (hs : L < s) :
    let w := lineReading (completedLine hμ hR hL) ((timeHeat R).T t (A (GNS.vacuum R)))
    MonotoneOn (w T) (Ici s) ∧ ∀ a ∈ Ici s, ContinuousWithinAt (w T) (Icc s a) a :=
  probe_axis hμ hR hL hr ht hA (f := fun _ => T) continuous_const
    (fun _ _ _ => le_rfl) (fun _ _ h => add_le_add_right h _) hs

theorem probe_right (T : ℝ) (hs : L < s) :
    let w := lineReading (completedLine hμ hR hL) ((timeHeat R).T t (A (GNS.vacuum R)))
    MonotoneOn (fun a => w (T-a) a) (Ici s) ∧
      ∀ a ∈ Ici s, ContinuousWithinAt (fun u => w (T-u) u) (Icc s a) a :=
  probe_axis hμ hR hL hr ht hA (f := fun a => T-a) (by fun_prop)
    (fun _ _ h => sub_le_sub_left h _) (by intro a b _; simp) hs

end UniqueCFT.Diamond.Future
end
