module

public import UniqueCFT.Lattice.Report.Lift.PairOutput
public import UniqueCFT.Lattice.Report.Lift.PairLimit

/-! The finite tower identity for the limiting table laws. First
take the mixed limit in a fixed pair of boxes, then regroup the
input terms by the letters used by the specified output record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Radial Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ} {Y : ∀ j, Allowed P (s j*n)} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A} {R : ℝ} {O E : Finset Site}

theorem Mixed.finite_tower (hm : Mixed s W μ K) (hy : Mixed (fun j => s j*n) Y μ K)
    (hK : Local K R) (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (ho : O ⊆ E) (x : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ) :
    paired μ K a (fun y => finiteBack μ K D u E y f) O x E =
      average μ K a (cells n E) (fun z => factor D u O x z * f z) := by
  have h₁ : Tendsto (fun j => (((Y j).array E).law ν.val).mean (fun y =>
      (W j).back D.positive (D.gain ((W j).radial w a)) D.slot a E (Update.fill E a y) f *
        indicator O x (Update.fill E a y))) atTop
      (𝓝 (paired μ K a (fun y => finiteBack μ K D u E y f) O x E)) := by
    unfold paired average Law.mean
    exact tendsto_finsetSum _ fun z _ => (hy.prior a E z).mul
      ((hm.back_limit (D := D) E (Update.fill E a z) f hK hu).mul_const _)
  have h₂ : Tendsto (fun j => (((W j).array (cells n E)).law ν.val).mean (fun z =>
      factor D ((W j).radial w a) O x (Update.fill _ a z) * f (Update.fill _ a z)))
      atTop (𝓝 (average μ K a (cells n E) (fun z => factor D u O x z * f z))) := by
    unfold average Law.mean
    exact tendsto_finsetSum _ fun z _ => (hm.prior a _ z).mul
      ((((factor_continuous D O x (Update.fill _ a z)).tendsto u).comp hu).mul_const _)
  exact tendsto_nhds_unique (h₁.congr fun j => output_pair (hr j) ho x f) h₂

theorem factor_reads (D : Step P n w a) (u : Space P.menu.A)
    (O : Finset Site) (x : Site → P.menu.A) : Reads (cells n O) (factor D u O x) := by
  intro y z he
  refine Finset.prod_congr rfl fun i hi => congrArg (fun q => Law.mass q (x i))
    ((D.rule.update D.positive (D.gain u) P.menu.mark).local_rule i y z ?_)
  exact fun k hk => he k (Finset.mem_biUnion.mpr ⟨i,hi,hk⟩)

theorem indicator_filled {A : Type} (J : Finset Site) (a : A) (z : ↥J → A) (y : Site → A) :
    indicator J (Update.fill J a z) y = if J.restrict y = z then 1 else 0 := by
  have he : (∀ i ∈ J, y i = Update.fill J a z i) ↔ J.restrict y = z := by
    constructor
    · intro h
      funext i
      simpa only [Finset.restrict,Update.fill,dite_eq_left i.property] using h i.val i.property
    · rintro rfl i hi
      simp [Update.fill,hi]
  simp only [indicator,he]

theorem average_split {A : Type} [Fintype A] (μ : FieldLaw) (K : Kernel A) (a : A)
    (J S : Finset Site) (f g : (Site → A) → ℝ) (hg : Reads S g) :
    average μ K a J (fun z => g z * f z) =
      ∑ y : ↥S → A, paired μ K a f S (Update.fill S a y) J * g (Update.fill S a y) := by
  unfold paired average
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let x := Update.fill J a z
  rw [Finset.sum_eq_single_of_mem (S.restrict x) (Finset.mem_univ _)]
  · have he : g (Update.fill S a (S.restrict x)) = g x :=
      hg _ _ (fun i hi => by simp [Update.fill,hi])
    simp only [indicator_filled,x,ite_true,mul_one] at he ⊢
    rw [he]
    ac_rfl
  intro y _ hy
  unfold x at hy
  simp only [indicator_filled,ite_eq_right (Ne.symm hy),mul_zero,zero_mul]

end UniqueCFT.Report.Lift
end
