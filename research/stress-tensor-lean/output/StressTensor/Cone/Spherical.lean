module

public import StressTensor.Cone.Boundary
public import StressTensor.Shear.Shell

/-! A cone of positive interior readings evolves under the actual radial
semigroup. On the lowest level the closed cone can be taken directly in
the Hilbert space of the limiting magnetic field. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter UniqueCFT.Radial StressTensor.Shear
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {A : Set (Space μ)} {x y : Space μ}

def Lowest (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (x : Space μ) : Prop :=
  Sector hμ x ∧ Mode hcf.1 3 x

theorem Lowest.sub (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y) :
    Lowest hμ hcf (x-y) := by
  refine ⟨hx.1.sub hy.1,fun t ht => ?_⟩
  rw [map_sub,hx.2 t ht,hy.2 t ht,smul_sub]

theorem Lowest.smul (hx : Lowest hμ hcf x) (r : ℝ) :
    Lowest hμ hcf (r • x) := by
  refine ⟨hx.1.smul r,fun t ht => ?_⟩
  rw [map_smul,hx.2 t ht,smul_comm]

theorem Lowest.add (hx : Lowest hμ hcf x) (hy : Lowest hμ hcf y) :
    Lowest hμ hcf (x+y) := by
  have hz : Lowest hμ hcf 0 := by
    constructor
    · constructor <;> simp [UniqueCFT.Radial.Even]
    · intro t _
      rw [map_zero,smul_zero]
  simpa only [zero_sub,sub_neg_eq_add] using hx.sub (hz.sub hy)

theorem lowest_zero (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ) :
    Lowest hμ hcf 0 := by
  constructor
  · constructor <;> simp [UniqueCFT.Radial.Even]
  · intro t _
    rw [map_zero,smul_zero]

theorem lowest_closed (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ) :
    IsClosed {x | Lowest hμ hcf x} := by
  have he : {x | Lowest hμ hcf x} =
      {x | spin hμ x = x} ∩ {x | reflect hμ (axis 0) x = -x} ∩
      {x | reflect hμ (axis 1) x = -x} ∩ {x | reflect hμ (axis 2) x = x} ∩
      {x | reflect hμ (axis 1 - axis 0) x = x} ∩ (level hcf.1 3 : Set (Space μ)) := by
    ext x
    exact ⟨fun h => ⟨⟨⟨⟨⟨h.1.even,h.1.first⟩,h.1.second⟩,h.1.third⟩,h.1.swap⟩,
      (mem_level_iff hμ hcf).mpr h.2⟩,
      fun ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ => ⟨⟨a,b,c,d,e⟩,(mem_level_iff hμ hcf).mp f⟩⟩
  have := finite_level hμ hcf.1 3
  rw [he]
  exact (((((isClosed_eq (spin hμ).continuous continuous_id).inter
    (isClosed_eq (reflect hμ (axis 0)).continuous continuous_id.neg)).inter
    (isClosed_eq (reflect hμ (axis 1)).continuous continuous_id.neg)).inter
    (isClosed_eq (reflect hμ (axis 2)).continuous continuous_id)).inter
    (isClosed_eq (reflect hμ (axis 1 - axis 0)).continuous continuous_id)).inter
    (level hcf.1 3).isClosed_of_finiteDimensional

/-- The local input need only be closed under positive combinations and
inward dilation. It need not be closed in any operator topology. -/
structure Source (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (A : Set (Space μ)) : Prop where
  zero : 0 ∈ A
  add : ∀ {u v}, u ∈ A → v ∈ A → u + v ∈ A
  smul : ∀ {u}, u ∈ A → ∀ {r : ℝ}, 0 ≤ r → r • u ∈ A
  sector : ∀ {u}, u ∈ A → Sector hμ u
  inward : ∀ {u}, u ∈ A → ∀ {t : ℝ}, 0 ≤ t → S hcf.1 t u ∈ A

def sectionAtThree (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (A : Set (Space μ)) : Set (Space μ) :=
  closure A ∩ {x | Lowest hμ hcf x}

theorem Source.cut (h : Source hμ hcf A) :
    Cut (Lowest hμ hcf) (sectionAtThree hμ hcf A) := by
  refine ⟨fun hx hy => hx.sub hy,fun hx r => hx.smul r,fun hx => hx.2,
    ⟨subset_closure h.zero,lowest_zero hμ hcf⟩,?_,?_,
    isClosed_closure.inter (lowest_closed hμ hcf)⟩
  · intro u v hu hv
    obtain ⟨f,hf,hfu⟩ := mem_closure_iff_seq_limit.mp hu.1
    obtain ⟨g,hg,hgv⟩ := mem_closure_iff_seq_limit.mp hv.1
    exact ⟨mem_closure_of_tendsto (hfu.add hgv) (Eventually.of_forall fun n => h.add (hf n) (hg n)),
      Lowest.add (hcf := hcf) hu.2 hv.2⟩
  · intro u hu r hr
    obtain ⟨f,hf,hfu⟩ := mem_closure_iff_seq_limit.mp hu.1
    exact ⟨mem_closure_of_tendsto (hfu.const_smul r) (Eventually.of_forall fun n => h.smul (hf n) hr),
      Lowest.smul (hcf := hcf) hu.2 r⟩

theorem Source.projected (h : Source hμ hcf A) (hl : Exclusion hμ hcf.1) (hx : x ∈ A) :
    component hcf.1 3 x ∈ sectionAtThree hμ hcf A := by
  refine ⟨mem_closure_of_tendsto (scaled_limit hcf hl (h.sector hx)) ?_,
    (h.sector hx).at_level hcf 3,component_mode hμ hcf 3 x⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact h.smul (h.inward hx ht) (Real.exp_pos _).le

theorem Source.dual (h : Source hμ hcf A) (hl : Exclusion hμ hcf.1)
    (hy : Mode hcf.1 3 y) :
    Dual (sectionAtThree hμ hcf A) y ↔ Dual A y := by
  constructor
  · intro hd u hu
    have he := hd _ (h.projected hl hu)
    rwa [component_inner,component_self _ hy] at he
  · intro hd u hu
    obtain ⟨f,hf,hfu⟩ := mem_closure_iff_seq_limit.mp hu.1
    exact ge_of_tendsto (hfu.inner tendsto_const_nhds)
      (Eventually.of_forall fun n => hd _ (hf n))

end StressTensor.Cone
end
