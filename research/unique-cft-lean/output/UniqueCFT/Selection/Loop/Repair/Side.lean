module

public import UniqueCFT.Selection.Loop.Repair.Definition
import Mathlib.Tactic.Linarith

/-! Joint measurability of both sides of the lower contact. Rescale
the swept arc to a constant parameter interval including the endpoint
where its length is zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Lower

open MeasureTheory Set Real UniqueCFT.Geometry Geometry.CapGraph Entropy Sweep Repair
open scoped Classical

private theorem arc_family :
    MeasurableSet {p : ((ℝ × ℝ) × ℝ) × ℂ |
      p.2 ∈ ArcLoop.region p.1.1.1 p.1.1.2 0 p.1.2} := by
  let X := ((ℝ × ℝ) × ℝ) × ℂ
  let U (t : ℝ) := {p : X | dist p.2 (ArcLoop.orbit p.1.1.1 (t*p.1.2)) < p.1.1.2}
  have hu (t : ℝ) : IsOpen (U t) := by
    have hc : Continuous (fun p : X => ArcLoop.orbit p.1.1.1 (t*p.1.2)) :=
      (Complex.continuous_ofReal.comp continuous_fst.fst.fst).mul
        (continuous_subtypeVal.comp (Circle.exp.continuous.comp
          (continuous_const.mul continuous_fst.snd)))
    exact isOpen_lt (continuous_snd.dist hc) continuous_fst.fst.snd
  have hs : MeasurableSet {p : X | 0 ≤ p.1.2} :=
    measurableSet_le measurable_const measurable_fst.snd
  convert hs.inter (isOpen_biUnion (s := Icc (0:ℝ) 1) (fun t _ => hu t)).measurableSet using 1
  ext p
  simp only [mem_ofPred_eq,ArcLoop.mem,mem_inter_iff,mem_iUnion,exists_prop,U]
  constructor
  · rintro ⟨θ,hθ,he⟩
    refine ⟨hθ.1.trans hθ.2,?_⟩
    rcases (hθ.1.trans hθ.2).lt_or_eq with hp|hp
    · refine ⟨θ/p.1.2,⟨div_nonneg hθ.1 hp.le,(div_le_one hp).mpr hθ.2⟩,?_⟩
      change dist p.2 (ArcLoop.orbit p.1.1.1 (θ/p.1.2*p.1.2)) < p.1.1.2
      rwa [div_mul_cancel₀ _ hp.ne']
    have ht : θ = 0 := le_antisymm (hθ.2.trans hp.ge) hθ.1
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    change dist p.2 (ArcLoop.orbit p.1.1.1 (0*p.1.2)) < p.1.1.2
    rwa [zero_mul,← ht]
  rintro ⟨hp,t,ht,h⟩
  exact ⟨_,⟨mul_nonneg ht.1 hp,mul_le_of_le_one_left hp ht.2⟩,h⟩

variable {X : Type*} [MeasurableSpace X] {N R s β ψ φ : X → ℝ}

private theorem measurable_frame {p : X → Plane} {θ : X → ℝ} {z : X → ℂ} (δ : ℝ)
    (hn : Measurable N) (hp : Measurable p) (ht : Measurable θ) (hs : Measurable s)
    (hz : Measurable z) :
    Measurable (fun x => frame (N x) (p x) (θ x) (s x) δ (z x)) := by
  have hm : Measurable (fun x => sign (s x)) := by
    unfold sign
    exact Measurable.ite (measurableSet_lt hs measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hs) measurable_const measurable_const)
  have hh : Measurable (fun x => face (s x) δ (z x)) :=
    Complex.measurableEquivRealProd.symm.measurable.comp
      (((Complex.measurable_re.comp hz).const_mul (-δ)).prodMk
        (hm.mul (Complex.measurable_im.comp hz)))
  exact (continuous_turn.measurable.comp (ht.prodMk hh)).add
    (continuous_asComplex.measurable.comp (hn.smul hp))

private theorem measurable_local {A : X → Set ℂ} {p : X → Plane} {θ : X → ℝ} (δ : ℝ)
    (hA : MeasurableSet {q : X × ℂ | q.2 ∈ A q.1}) (hn : Measurable N)
    (hp : Measurable p) (ht : Measurable θ) (hs : Measurable s) :
    MeasurableSet {q : X × ℂ | q.2 ∈ localSide (A q.1) (N q.1) (p q.1)
      (θ q.1) (s q.1) δ} := by
  have hf := measurable_frame δ (hn.comp (@measurable_fst X ℂ _ _)) (hp.comp measurable_fst)
    (ht.comp measurable_fst) (hs.comp measurable_fst) measurable_snd
  have hh := (measurable_fst.prodMk hf) hA
  have he : MeasurableSet {q : X × ℂ | 0 < s q.1} :=
    measurableSet_lt measurable_const (hs.comp measurable_fst)
  convert (he.inter hh).union (he.compl.inter hh.compl) using 1
  ext q
  by_cases hm : 0 < s q.1 <;> simp [localSide,Repair.side,hm]

theorem measurable_lower (hn : Measurable N) (hR : Measurable R)
    (hs : Measurable s) (hψ : Measurable ψ) :
    MeasurableSet {q : X × ℂ | q.2 ∈ lowerSide (N q.1) (R q.1) (s q.1) (ψ q.1)} := by
  have hθ : Measurable (fun x => outerAngle (ψ x)) := measurable_const.sub hψ
  have hp : Measurable (fun x => (R x+2*s x) • normal (outerAngle (ψ x))) :=
    (hR.add (hs.const_mul 2)).smul ((measurable_sin.comp hθ).prodMk (measurable_cos.comp hθ))
  apply measurable_local (A := fun x => arcWindow (N x) (R x) (s x) (ψ x)) (-1) _ hn hp hθ hs
  have hu := hn.mul hs
  have hh := (((hn.mul hR).add hu).prodMk hu).prodMk hψ
  exact ((hh.comp measurable_fst).prodMk measurable_snd) arc_family

theorem measurable_start (hn : Measurable N) (hR : Measurable R) (hs : Measurable s) (a : ℝ) :
    MeasurableSet {q : X × ℂ | q.2 ∈ startSide
      (FourArc.region (N q.1*R q.1) (N q.1*s q.1) a) (N q.1) (R q.1) (s q.1) a} := by
  have hp : Measurable (fun x => FourArc.p₀ (R x) (s x) a) :=
    (hR.add (hs.const_mul 2)).smul measurable_const
  apply measurable_local (A := fun x => FourArc.region (N x*R x) (N x*s x) a) 1 _
    hn hp (measurable_const (a := Geometry.angle (FourArc.n₀ a))) hs
  exact ((((hn.mul hR).prodMk (hn.mul hs)).comp measurable_fst).prodMk measurable_snd)
    (FourArc.measurable_region a)

end UniqueCFT.Selection.Loop.Lower
end
