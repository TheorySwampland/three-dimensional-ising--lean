module

public import UniqueCFT.Lattice.Report.Catalogue
public import UniqueCFT.Lattice.Report.Formula
public import UniqueCFT.Lattice.Report.Append
public import UniqueCFT.Lattice.Report.Robust
public import UniqueCFT.Lattice.Report.Response.Regular

/-! The same analytic recipes provide per-letter screening and a
nondegenerate odd magnetic score. Both statements hold in a common
neighborhood for the mean distance between the actual pattern rules. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Annulus (core zone)
open Entropy (Pattern)
open Response (Functional Magnetic)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R u T U V C m ε a δ c K : ℝ}
    {A B : Type} [Fintype A] [Fintype B] {F : Sensor A} {G : Sensor B} {L : Functional}

theorem RowBound.together (h : RowBound ν p u T U δ a F)
    (hm : 0 < m) (hg : ∀ ω b, m ≤ (G.read ω).mass b)
    (hs : G.Supported ν p a (core u a)) :
    RowBound ν p u T U (2 / m * δ) a (F.together G) := by
  obtain ⟨hf, v, hv, hb⟩ := h
  refine ⟨fun σ τ he => congrArg₂ Law.pair (hf σ τ he) (hs σ τ he), v, hv, ?_⟩
  rintro ⟨i,j⟩
  exact (loss_append _ _ _ (G.rule ν p a (core u a)) _ hm (fun _ => hg _) i j).trans
    (mul_le_mul_of_nonneg_left (hb i) (by positivity))

theorem RowBound.stable (h : RowBound ν p u T U δ a F)
    (hc : 0 < C) (hm : 0 < m) (hf : ∀ ω i, m ≤ (F.read ω).mass i)
    (he : 4 * C * δ ≤ ε) {d : ℝ} (hd : d ≤ δ * m / 4)
    (hsep : ∀ v ≤ T, ∀ B, Disjoint B (core V a) →
      Entropy.Transfer.Separates ν.val (core u a) (zone v U a) B ∧
        Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val (zone v U a) B) C) :
    StableAt ν p u V ε d a F := by
  obtain ⟨hs, v, hv, hb⟩ := h
  have h₀ := stableAt_of_loss hc hm hf hs (hsep v hv) hb
  exact ⟨hs, fun S hS i => (h₀.2 S (hS.trans hd) i).mono (Finset.Subset.refl _)
    (Finset.Subset.refl _) he⟩

/-- The signed coefficient is measured at the actual microscopic scale.
The local stochastic rule can depend on the mesh. -/
def Responsive (ν : CriticalState) (p : NormalizationTest) (L : Functional)
    (u V ε δ c K a : ℝ) (F : Sensor A) (H : A → ℝ) : Prop :=
  StableAt ν p u V ε δ a F ∧ ∀ S : Pattern (core u a) → Law A,
    (microscopic ν (core u a)).mean (fun x => (F.rule ν p a (core u a) x).distance (S x)) ≤ δ →
    Response.gain ν a * L (Response.output S H) ∈ Set.Icc c K

/-- A common finite table of recipes, valid near every true tangent and
covering all sufficiently fine real meshes. The mark and the involution
are shared between all recipes. -/
structure Menu (ν : CriticalState) (p : NormalizationTest) (L : Functional)
    (r R V ε K : ℝ) where
  I : Type
  [index : Fintype I]
  A : Type
  [finite : Fintype A]
  flip : A → A
  involutive : Function.Involutive flip
  mark : A → ℝ
  unit : ∀ b, |mark b| = 1
  odd : ∀ b, mark (flip b) = -mark b
  radius : I → ℝ
  extent : ∀ i, radius i ∈ Set.Icc r R
  floor : ℝ
  pos : 0 < floor
  slack : ℝ
  room : 0 < slack
  low : ℝ
  nonzero : 0 < low
  rule : ∀ i, Formula flip (radius i) floor
  tangent : ∀ μ : FieldLaw, NeBot (atField ν p μ) →
    ∃ i, ∀ᶠ a in atField ν p μ,
      Responsive ν p L (radius i) V ε slack low K a (rule i).sensor mark
  late : ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∃ i, Responsive ν p L (radius i) V ε slack low K a (rule i).sensor mark

attribute [instance] Menu.index Menu.finite

theorem exists_menu (hL : Magnetic ν L K) (p : NormalizationTest)
    (hr : 0 < r) (hR : r < R) (hv : R < V) (hV : V ≤ 1) (he : 0 < ε) :
    Nonempty (Menu ν p L r R V ε K) := by
  obtain ⟨t, ht, ht'⟩ := exists_between hv
  obtain ⟨T, hT, hT'⟩ := exists_between ht'
  obtain ⟨U, hU, hU'⟩ := exists_between hT'
  obtain ⟨C, hC, hsep⟩ := Annulus.exists_history_bound ν (((hr.trans hR).trans ht).trans hT) hU hU'
  have hc := zero_lt_one.trans_le hC
  let d := ε / (4 * C)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨P⟩ := exists_catalogue ν p hr hR ht hT hU.le (show 0 < d / 8 by positivity)
  obtain ⟨G, hg, hflip, c, hc', δ, hδ, hbit⟩ := hL.regular_bit p hr
  let φ := fun z : P.A × Bool => (P.flip z.1, !z.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨i, b⟩
    simp [φ, P.involutive i]
  let H := fun z : P.A × Bool => Response.score z.2
  let m := P.floor * (1/4)
  have hm : 0 < m := mul_pos P.pos (by norm_num)
  have hreg (i : P.I) : ((P.sensor i).together G).Regular (P.radius i) m :=
    (P.regular i).together (hg.weaken (P.extent i).1 le_rfl) P.pos.le (by norm_num)
  have hsym (i : P.I) (ω : TemperedField) (b : P.A × Bool) :
      (((P.sensor i).together G).read (-ω)).mass (φ b) =
      (((P.sensor i).together G).read ω).mass b :=
    congrArg₂ (· * ·) (P.symmetric i ω b.1) (hflip ω b.2)
  choose Q hQ using fun i => Formula.exists_of_regular hφ (hreg i) (hsym i)
  let D := min δ (d * m / 4)
  have hlate : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i : P.I,
      RowBound ν p (P.radius i) T U (d/8) a (P.sensor i) →
        Responsive ν p L (P.radius i) V ε D c K a (Q i).sensor H := by
    filter_upwards [self_mem_nhdsWithin, hsep, hbit] with a ha hsep' hbit' i hi
    rw [hQ]
    have hi' := (P.extent i).2.trans (ht.le.trans hT.le)
    have hb := hi.together (by norm_num : (0 : ℝ) < 1/4) hg.lower
      (hbit'.1.mono (Annulus.core_mono ha (P.extent i).1))
    rw [show (2:ℝ) / (1/4) * (d/8) = d by ring] at hb
    exact ⟨hb.stable hc hm (hreg i).lower (mul_div_cancel₀ _ (by positivity)).le
      (min_le_right _ _) (fun v hv' => hsep' _ v hi' hv'), fun S hS =>
      hbit'.2 _ (P.extent i).1 ((P.extent i).2.trans (hv.le.trans hV))
        (P.sensor i) S (hS.trans (min_le_left _ _))⟩
  refine ⟨⟨P.I, P.A × Bool, φ, hφ, H, fun z => Response.score_abs z.2,
    fun z => Response.score_flip z.2, P.radius, P.extent, m, hm, D, by unfold D; positivity,
    c, hc', Q, ?_, ?_⟩⟩
  · intro μ hμ
    obtain ⟨i, hi⟩ := P.tangent μ hμ
    exact ⟨i, (hi.and (hlate.filter_mono inf_le_left)).mono fun _ h => h.2 i h.1⟩
  · filter_upwards [P.late, hlate] with a ha ha'
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, ha' i hi⟩

end UniqueCFT.Report
end
