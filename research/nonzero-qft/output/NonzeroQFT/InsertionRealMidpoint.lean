module

public import NonzeroQFT.InsertionPointOperator
public import NonzeroQFT.TranslationVacuum

/-! Real point words at the vacuum and at one application of the midpoint field. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom Set
open scoped InnerProductSpace Topology

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}

/-- There are no smearing factors in the vacuum point word. -/
theorem isPointWord_vacuum {m : FieldMirror} (D : Datum μ m) (x : Config 2 0) :
    IsPointWord D x (vacuum D) := by
  intro ε hε
  exact ⟨1, zero_lt_one, fun f _ => by simpa [wordOfProbes, vacuum] using hε⟩

private theorem eval_kernel_cast {n l : ℕ} (h : n = l) (x : Config 2 l) :
    K n (fun j => x (j.cast h)) = K l x := by
  subst l
  rfl

/-- Pairing a real separated point word with the vacuum recovers its density
at the tuple in the original order. -/
theorem inner_vacuum_of_isPointWord {m : FieldMirror} (D : Datum μ m)
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z})
    {k : ℕ} {x : Config 2 k} (hx : ∀ a, 0 < m.level (x a)) (hxi : Function.Injective x)
    {X : Hilbert D} (hX : IsPointWord D x X) : ⟪vacuum D, X⟫_ℂ = (K k x : ℂ) := by
  let z : Config 2 0 := Fin.elim0
  let f := Fin.append (fun a => m.reflect.symm (z a)) x
  have hf : f = fun j => x (j.cast (Nat.zero_add k)) := by
    funext j
    refine Fin.addCases (fun a => Fin.elim0 a) (fun a => ?_) j
    simp only [f, Fin.append_right]
    congr 1
    apply Fin.ext
    simp
  have hi : Function.Injective f := hf ▸ hxi.comp (Fin.cast_injective _)
  have he := inner_of_isPointWord hM hK (isPointWord_vacuum D z) hX (fun a => Fin.elim0 a)
    hx hi ((hc _).continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds hi))
  change ⟪vacuum D, X⟫_ℂ = (K (0+k) f : ℂ) at he
  simpa only [hf, eval_kernel_cast] using he

private theorem isPointWord_cast {m : FieldMirror} {D : Datum μ m}
    {n l : ℕ} (h : n = l) {x : Config 2 n} {w : Hilbert D} (hx : IsPointWord D x w) :
    IsPointWord D (fun j : Fin l => x (j.cast h.symm)) w := by
  subst l
  exact hx

variable {i : Fin 3} {t : ℝ} (D : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z}) (ht : 0 < t)

/-- In the one-step orbit the midpoint is the first factor. The old point word
follows it in its original order, translated by one full step. -/
theorem isPointWord_pointOrbit_one_cons {k : ℕ} (x : Config 2 k)
    (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x) :
    IsPointWord D (Fin.cons ((t / 2) • (Pi.single i 1 : Point 2))
        (fun j => x j + t • (Pi.single i 1 : Point 2)))
      (pointOrbit D hM hK hc ht x hx hxi 1) := by
  have h := isPointWord_cast (Nat.one_add k) (isPointWord_pointOrbit D hM hK hc ht x hx hxi 1)
  convert h using 1
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · have hcast : (0 : Fin (k + 1)).cast (Nat.one_add k).symm = (0 : Fin 1).castAdd k := by
      apply Fin.ext
      simp
    simp [hcast]
  · have hcast : a.succ.cast (Nat.one_add k).symm = Fin.natAdd 1 a := by
      apply Fin.ext
      simp [Nat.add_comm]
    simp [hcast]

/-- The actual self-adjoint insertion sends any representative of the point word
to its one-step orbit vector. -/
theorem PointInsertion.graph_pointWord {k : ℕ} (A : PointInsertion D hM hK hc ht)
    (x : Config 2 k) (hx : ∀ a, 0 < x a i) (hxi : Function.Injective x)
    {X Y : Hilbert D} (hX : IsPointWord D x X)
    (hY : IsPointWord D (insertionPointCenters i t 1 x) Y) :
    (X,Y) ∈ A.operator.graph := by
  rw [hX.eq (isPointWord_pointOrbit_zero D hM hK hc ht x hx hxi) hx,
    hY.eq (isPointWord_pointOrbit D hM hK hc ht x hx hxi 1) (insertionPointCenters_pos i ht 1 hx)]
  exact A.graph_orbit x hx hxi 0

theorem PointInsertion.graph_pointWord_cons {k : ℕ} (A : PointInsertion D hM hK hc ht)
    (x : Config 2 k) (hx : ∀ a, 0 < x a i) (hxi : Function.Injective x)
    {X Y : Hilbert D} (hX : IsPointWord D x X)
    (hY : IsPointWord D (Fin.cons ((t / 2) • (Pi.single i 1 : Point 2))
      (fun j => x j + t • (Pi.single i 1 : Point 2))) Y) :
    (X,Y) ∈ A.operator.graph := by
  rw [hX.eq (isPointWord_pointOrbit_zero D hM hK hc ht x hx hxi) hx,
    hY.eq (isPointWord_pointOrbit_one_cons D hM hK hc ht x hx hxi) ?_]
  · exact A.graph_orbit x hx hxi 0
  · refine Fin.cases ?_ (fun a => ?_)
    · change 0 < ((t / 2) • (Pi.single i 1 : Point 2)) i
      simpa using half_pos ht
    · change 0 < (x _ + t • (Pi.single i 1 : Point 2)) i
      simpa using add_pos (hx a) ht

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
