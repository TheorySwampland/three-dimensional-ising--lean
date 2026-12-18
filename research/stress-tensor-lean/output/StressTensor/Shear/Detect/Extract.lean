module

public import StressTensor.Shear.Detect.Partition
public import StressTensor.Shear.Detect.Inward
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A nonzero separated magnetic measurement persists along a sequence of
positive probes shrinking to two distinct points.  The probes need no
fixed profile or matching rate of shrinkage.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open MeasureTheory Filter UniqueCFT.Radial QFTInfra.Foundation Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {Δ : ℝ} {f g : RealTest} (hm : Lower.Magnetic μ Δ)

theorem vector_comm (f g : RealTest) : hm.vector f g = hm.vector g f := by
  apply Lp.ext
  filter_upwards [hm.vector_ae f g,hm.vector_ae g f] with ω hf hg
  rw [hf,hg,mul_comm]

def reading (X : Ambient μ) (g : RealTest) : RealTest →ₗ[ℝ] ℝ where
  toFun f := ⟪X,hm.vector f g⟫
  map_add' f h := by
    have he : hm.vector (f+h) g = hm.vector f g + hm.vector h g := by
      apply Lp.ext
      filter_upwards [hm.vector_ae (f+h) g,hm.vector_ae f g,hm.vector_ae h g,
        Lp.coeFn_add (hm.vector f g) (hm.vector h g)] with ω h₁ h₂ h₃ h₄
      rw [h₁,h₄,Pi.add_apply,h₂,h₃,map_add,add_mul]
    rw [he,inner_add_right]
  map_smul' c f := by
    have he : hm.vector (c • f) g = c • hm.vector f g := by
      apply Lp.ext
      filter_upwards [hm.vector_ae (c • f) g,hm.vector_ae f g,
        Lp.coeFn_smul c (hm.vector f g)] with ω h₁ h₂ h₃
      rw [h₁,h₃,Pi.smul_apply,h₂,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
    rw [he,real_inner_smul_right]
    rfl

theorem localize_pair {ε r : ℝ} (hr : 0 < r) {X : Ambient μ}
    (hi : Interior f g) (hn : ε * mass f * mass g < |⟪X,hm.vector f g⟫|) :
    ∃ x ∈ tsupport ⇑f, ∃ y ∈ tsupport ⇑g, ∃ a b : RealTest,
      IsUnitBumpAt a x r ∧ IsUnitBumpAt b y r ∧ ε < |⟪X,hm.vector a b⟫| := by
  rw [mul_right_comm] at hn
  obtain ⟨x,hx,a,ha,hn'⟩ := localize (reading hm X g) hr hi.compact_f hi.nonneg_f hn
  change ε * mass g < |⟪X,hm.vector a g⟫| at hn'
  rw [vector_comm] at hn'
  obtain ⟨y,hy,b,hb,hb'⟩ := localize (reading hm X a) hr hi.compact_g hi.nonneg_g hn'
  exact ⟨x,hx,y,hy,a,b,ha,hb,by rw [vector_comm]; exact hb'⟩

theorem pinches_of_moving {x : Point 2} {y : ℕ → Point 2} {a : ℕ → RealTest}
    {r : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (ha : ∀ n, IsUnitBumpAt (a n) (y n) (r n)) : Pinches x a := by
  intro δ hδ
  have ht : Tendsto (fun n => r n + dist (y n) x) atTop (𝓝 0) := by
    simpa using hr.add (hy.dist tendsto_const_nhds (b := x))
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  refine ⟨(ha n).nonneg,(ha n).mass,fun z hz => ?_⟩
  exact (dist_triangle z (y n) x).trans
    ((add_le_add_left ((ha n).support hz) _).trans (le_of_lt hn))

theorem extract {X : Ambient μ} (hi : Interior f g) (hn : ⟪X,hm.vector f g⟫ ≠ 0) :
    ∃ x ∈ inside 1, ∃ y ∈ inside 1, x ≠ y ∧ ∃ a b : ℕ → RealTest,
      Pinches x a ∧ Pinches y b ∧ ¬ Tendsto (fun n => ⟪X,hm.vector (a n) (b n)⟫)
        atTop (𝓝 0) := by
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * mass f * mass g < |⟪X,hm.vector f g⟫| := by
    have ht : Tendsto (fun ε : ℝ => ε * mass f * mass g) (𝓝[>] 0) (𝓝 0) := by
      simpa only [id_eq,zero_mul] using
        ((tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) (s := Set.Ioi 0)
          tendsto_id).mul_const (mass f)).mul_const (mass g)
    exact ht.eventually (gt_mem_nhds (abs_pos.mpr hn))
  obtain ⟨ε,hs,hε⟩ := (hs.and self_mem_nhdsWithin).exists
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  choose x hx y hy a b ha hb hlarge using fun n => localize_pair hm (hp n) hi hs
  obtain ⟨⟨z,t⟩,hzt,k,hk,hk'⟩ := (hi.compact_f.isCompact.prod
    hi.compact_g.isCompact).tendsto_subseq (x := fun n => (x n,y n)) (fun n => ⟨hx n,hy n⟩)
  have hne : z ≠ t := fun h => Set.disjoint_left.mp hi.disjoint hzt.1 (h.symm ▸ hzt.2)
  refine ⟨z,hi.inside_f hzt.1,t,hi.inside_g hzt.2,hne,a ∘ k,b ∘ k,
    pinches_of_moving hk'.fst_nhds (hr.comp hk.tendsto_atTop) (fun n => ha (k n)),
    pinches_of_moving hk'.snd_nhds (hr.comp hk.tendsto_atTop) (fun n => hb (k n)),?_⟩
  intro h
  have h' : Tendsto (fun n => |⟪X,hm.vector (a (k n)) (b (k n))⟫|) atTop (𝓝 0) :=
    by simpa only [abs_zero,Function.comp_apply] using h.abs
  exact (not_le.mpr hε) (ge_of_tendsto h' (Eventually.of_forall
    fun n => (hlarge (k n)).le))

end StressTensor.Shear.Detect
