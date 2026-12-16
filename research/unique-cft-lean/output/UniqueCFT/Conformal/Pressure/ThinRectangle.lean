module

public import UniqueCFT.Conformal.Pressure.ThinRemove
public import UniqueCFT.Entropy.Pulse.Comparison
public import UniqueCFT.Geometry.Pulse.Short.AnchorRoof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The price of the marked interval is independent of a compact signed
background. The upper comparison uses the two reflected cells. The
lower comparison uses a double removal on a single spacelike graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Filter
open PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {w : ℝ} {f g : Profile}

theorem anchor_hat (hf : Small w f) :
    ∃ b, Roof b ∧ Inner w b ∧ ∀ x, 2*f x ≤ b x := by
  have hw := hf.pos
  let b := tent 0 (w/8) 1
  have hb : Roof b := Roof.hat (by positivity) one_pos
  refine ⟨b,hb,⟨regular_roof hb,hw,hb.nonneg,?_,?_⟩,?_⟩
  · intro x
    exact max_le (by positivity) (sub_le_self _ (mul_nonneg zero_le_one (abs_nonneg _)))
  · intro x hx
    have h := (hb.nonneg x).lt_of_ne hx.symm
    simp only [b,tent,sub_zero,one_mul,lt_max_iff,lt_self_iff_false,false_or] at h
    exact (sub_pos.mp h).le
  · intro x
    by_cases he : f x = 0
    · rw [he,mul_zero]
      exact hb.nonneg x
    apply le_trans _ (le_max_right _ _)
    rw [one_mul,sub_zero]
    linarith only [hw,hf.height x,hf.support x he]

namespace ThinPlane

variable [TopologicalSpace.SeparableSpace H] (p : ThinPlane G)
    (D : CutData K.system) (v : Vacuum G.vacuum)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) → Nonempty (CompactTests G.net V))

include p D v hh hr hp hct

theorem bracket (hg : Remote w g) (hf : Small w f) :
    Nonempty (PulseWord.Algebra.Bracket G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w g)) (G.net.alg (leftover w 0))) := by
  obtain ⟨b,hb,hi,hfb⟩ := anchor_hat hf
  obtain ⟨k,hk,hgk,a⟩ := hg.anchor_roof hi
  have hg' : ∀ x, 2*g x ≤ k x := fun x =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans (hgk x)
  have he := p.removed D hh hr hp hct hg.pos a hb hk hfb hg'
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hu (n : ℕ) : 0 < r n := by unfold r; positivity
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hu⟩
  have hinner : ∀ x, 0 < b x → x ∈ Icc (-w) w := by
    intro x hx
    obtain ⟨hl,hr⟩ := a.inner x hx
    exact ⟨by linarith only [hl,a.pos],by linarith only [hr,a.pos]⟩
  obtain ⟨sep⟩ := separated_roofs (N := G.net) (a := -w) (b := w) hu ht hb hk
    (neg_le_self hg.pos.le) a.pos hinner a.outer
  obtain ⟨l,u,T,ha,hl⟩ := Pressure.Budget.added_of_range K D v p.planar p.control hh hp hg hf
    (Pressure.Budget.join_rest K D hh hr hp (Small.zero hg.pos))
    (Pressure.Budget.join_rest K D hh hr hp hf)
  exact ⟨(G.net.cut 0).commutant,fun n => thinOpening G.net (hu n) b,
    fun n => thinOpening G.net (hu n) k,l,u,T,(ht'.eventually he).mono fun n hn => hn (hu n),
    ha,sep.tendsto_of_range K v p.planar p.control,hl⟩

theorem rectangle (hg : Remote w g) (hf : Small w f) :
    chargeAt G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w g)) =
    chargeAt G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w 0)) :=
  (p.bracket D v hh hr hp hct hg hf).some.eq v
    (cap_anti (Pressure.oppositeCut_mono _ hf.nonneg) _) (cap_apart _ _)

end ThinPlane
end UniqueCFT.Entropy.Pulse
end
