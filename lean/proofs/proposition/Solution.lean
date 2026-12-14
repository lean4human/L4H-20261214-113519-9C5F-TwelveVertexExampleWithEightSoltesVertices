import Target

open SimpleGraph

private theorem certifiedDistances {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : V → V → ℕ)
    (zero : ∀ u v, d u v = 0 ↔ u = v)
    (step : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (descend : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d u w = d v w + 1) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have lower : ∀ {u v} (p : G.Walk u v) (w : V), d u w ≤ p.length + d v w := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v x edge tail ih =>
      intro w
      have h := step u v w edge
      have ht := ih w
      simp only [Walk.length_cons]
      omega
  have upper (u w : V) : ∃ p : G.Walk u w, p.length = d u w := by
    generalize he : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp he
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      have hne : u ≠ w := by
        rintro rfl
        have := (zero u u).mpr rfl
        omega
      obtain ⟨v, edge, h⟩ := descend u w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have conn : G.Connected := ⟨fun u w => by
    obtain ⟨p, _⟩ := upper u w
    exact ⟨p⟩⟩
  refine ⟨conn, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper u w
    rw [← hp]
    exact G.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    simpa [hp, (zero w w).mpr rfl] using lower p w

private def originalTable : Array (Array ℕ) := #[#[0, 1, 1, 2, 3, 3, 4, 4, 3, 2, 2, 1],
  #[1, 0, 1, 2, 3, 3, 4, 5, 4, 3, 3, 2],
  #[1, 1, 0, 1, 2, 2, 3, 4, 4, 3, 3, 2],
  #[2, 2, 1, 0, 1, 1, 2, 3, 3, 4, 4, 3],
  #[3, 3, 2, 1, 0, 1, 2, 3, 3, 4, 5, 4],
  #[3, 3, 2, 1, 1, 0, 1, 2, 2, 3, 4, 4],
  #[4, 4, 3, 2, 2, 1, 0, 1, 1, 2, 3, 3],
  #[4, 5, 4, 3, 3, 2, 1, 0, 1, 2, 3, 3],
  #[3, 4, 4, 3, 3, 2, 1, 1, 0, 1, 2, 2],
  #[2, 3, 3, 4, 4, 3, 2, 2, 1, 0, 1, 1],
  #[2, 3, 3, 4, 5, 4, 3, 3, 2, 1, 0, 1],
  #[1, 2, 2, 3, 4, 4, 3, 3, 2, 1, 1, 0]]

private def erasedTables : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7],
    #[1, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6],
    #[2, 1, 0, 1, 1, 2, 3, 3, 4, 5, 5],
    #[3, 2, 1, 0, 1, 2, 3, 3, 4, 5, 5],
    #[3, 2, 1, 1, 0, 1, 2, 2, 3, 4, 4],
    #[4, 3, 2, 2, 1, 0, 1, 1, 2, 3, 3],
    #[5, 4, 3, 3, 2, 1, 0, 1, 2, 3, 3],
    #[5, 4, 3, 3, 2, 1, 1, 0, 1, 2, 2],
    #[6, 5, 4, 4, 3, 2, 2, 1, 0, 1, 1],
    #[7, 6, 5, 5, 4, 3, 3, 2, 1, 0, 1],
    #[7, 6, 5, 5, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 2, 3, 3, 4, 4, 3, 2, 2, 1],
    #[1, 0, 1, 2, 2, 3, 4, 4, 3, 3, 2],
    #[2, 1, 0, 1, 1, 2, 3, 3, 4, 4, 3],
    #[3, 2, 1, 0, 1, 2, 3, 3, 4, 5, 4],
    #[3, 2, 1, 1, 0, 1, 2, 2, 3, 4, 4],
    #[4, 3, 2, 2, 1, 0, 1, 1, 2, 3, 3],
    #[4, 4, 3, 3, 2, 1, 0, 1, 2, 3, 3],
    #[3, 4, 3, 3, 2, 1, 1, 0, 1, 2, 2],
    #[2, 3, 4, 4, 3, 2, 2, 1, 0, 1, 1],
    #[2, 3, 4, 5, 4, 3, 3, 2, 1, 0, 1],
    #[1, 2, 3, 4, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 6, 6, 5, 4, 4, 3, 2, 2, 1],
    #[1, 0, 7, 7, 6, 5, 5, 4, 3, 3, 2],
    #[6, 7, 0, 1, 1, 2, 3, 3, 4, 5, 5],
    #[6, 7, 1, 0, 1, 2, 3, 3, 4, 5, 5],
    #[5, 6, 1, 1, 0, 1, 2, 2, 3, 4, 4],
    #[4, 5, 2, 2, 1, 0, 1, 1, 2, 3, 3],
    #[4, 5, 3, 3, 2, 1, 0, 1, 2, 3, 3],
    #[3, 4, 3, 3, 2, 1, 1, 0, 1, 2, 2],
    #[2, 3, 4, 4, 3, 2, 2, 1, 0, 1, 1],
    #[2, 3, 5, 5, 4, 3, 3, 2, 1, 0, 1],
    #[1, 2, 5, 5, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 6, 5, 4, 4, 3, 2, 2, 1],
    #[1, 0, 1, 7, 6, 5, 5, 4, 3, 3, 2],
    #[1, 1, 0, 7, 6, 5, 5, 4, 3, 3, 2],
    #[6, 7, 7, 0, 1, 2, 3, 3, 4, 5, 5],
    #[5, 6, 6, 1, 0, 1, 2, 2, 3, 4, 4],
    #[4, 5, 5, 2, 1, 0, 1, 1, 2, 3, 3],
    #[4, 5, 5, 3, 2, 1, 0, 1, 2, 3, 3],
    #[3, 4, 4, 3, 2, 1, 1, 0, 1, 2, 2],
    #[2, 3, 3, 4, 3, 2, 2, 1, 0, 1, 1],
    #[2, 3, 3, 5, 4, 3, 3, 2, 1, 0, 1],
    #[1, 2, 2, 5, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 4, 4, 3, 2, 2, 1],
    #[1, 0, 1, 2, 3, 4, 5, 4, 3, 3, 2],
    #[1, 1, 0, 1, 2, 3, 4, 4, 3, 3, 2],
    #[2, 2, 1, 0, 1, 2, 3, 3, 4, 4, 3],
    #[3, 3, 2, 1, 0, 1, 2, 2, 3, 4, 4],
    #[4, 4, 3, 2, 1, 0, 1, 1, 2, 3, 3],
    #[4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 3],
    #[3, 4, 4, 3, 2, 1, 1, 0, 1, 2, 2],
    #[2, 3, 3, 4, 3, 2, 2, 1, 0, 1, 1],
    #[2, 3, 3, 4, 4, 3, 3, 2, 1, 0, 1],
    #[1, 2, 2, 3, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 4, 4, 3, 2, 2, 1],
    #[1, 0, 1, 2, 3, 5, 5, 4, 3, 3, 2],
    #[1, 1, 0, 1, 2, 5, 5, 4, 3, 3, 2],
    #[2, 2, 1, 0, 1, 6, 6, 5, 4, 4, 3],
    #[3, 3, 2, 1, 0, 7, 7, 6, 5, 5, 4],
    #[4, 5, 5, 6, 7, 0, 1, 1, 2, 3, 3],
    #[4, 5, 5, 6, 7, 1, 0, 1, 2, 3, 3],
    #[3, 4, 4, 5, 6, 1, 1, 0, 1, 2, 2],
    #[2, 3, 3, 4, 5, 2, 2, 1, 0, 1, 1],
    #[2, 3, 3, 4, 5, 3, 3, 2, 1, 0, 1],
    #[1, 2, 2, 3, 4, 3, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 3, 2, 2, 1],
    #[1, 0, 1, 2, 3, 3, 5, 4, 3, 3, 2],
    #[1, 1, 0, 1, 2, 2, 5, 4, 3, 3, 2],
    #[2, 2, 1, 0, 1, 1, 6, 5, 4, 4, 3],
    #[3, 3, 2, 1, 0, 1, 7, 6, 5, 5, 4],
    #[3, 3, 2, 1, 1, 0, 7, 6, 5, 5, 4],
    #[4, 5, 5, 6, 7, 7, 0, 1, 2, 3, 3],
    #[3, 4, 4, 5, 6, 6, 1, 0, 1, 2, 2],
    #[2, 3, 3, 4, 5, 5, 2, 1, 0, 1, 1],
    #[2, 3, 3, 4, 5, 5, 3, 2, 1, 0, 1],
    #[1, 2, 2, 3, 4, 4, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 3, 2, 2, 1],
    #[1, 0, 1, 2, 3, 3, 4, 4, 3, 3, 2],
    #[1, 1, 0, 1, 2, 2, 3, 4, 3, 3, 2],
    #[2, 2, 1, 0, 1, 1, 2, 3, 4, 4, 3],
    #[3, 3, 2, 1, 0, 1, 2, 3, 4, 5, 4],
    #[3, 3, 2, 1, 1, 0, 1, 2, 3, 4, 4],
    #[4, 4, 3, 2, 2, 1, 0, 1, 2, 3, 3],
    #[3, 4, 4, 3, 3, 2, 1, 0, 1, 2, 2],
    #[2, 3, 3, 4, 4, 3, 2, 1, 0, 1, 1],
    #[2, 3, 3, 4, 5, 4, 3, 2, 1, 0, 1],
    #[1, 2, 2, 3, 4, 4, 3, 2, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 5, 2, 2, 1],
    #[1, 0, 1, 2, 3, 3, 4, 5, 3, 3, 2],
    #[1, 1, 0, 1, 2, 2, 3, 4, 3, 3, 2],
    #[2, 2, 1, 0, 1, 1, 2, 3, 4, 4, 3],
    #[3, 3, 2, 1, 0, 1, 2, 3, 5, 5, 4],
    #[3, 3, 2, 1, 1, 0, 1, 2, 5, 5, 4],
    #[4, 4, 3, 2, 2, 1, 0, 1, 6, 6, 5],
    #[5, 5, 4, 3, 3, 2, 1, 0, 7, 7, 6],
    #[2, 3, 3, 4, 5, 5, 6, 7, 0, 1, 1],
    #[2, 3, 3, 4, 5, 5, 6, 7, 1, 0, 1],
    #[1, 2, 2, 3, 4, 4, 5, 6, 1, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 5, 5, 2, 1],
    #[1, 0, 1, 2, 3, 3, 4, 5, 5, 3, 2],
    #[1, 1, 0, 1, 2, 2, 3, 4, 4, 3, 2],
    #[2, 2, 1, 0, 1, 1, 2, 3, 3, 4, 3],
    #[3, 3, 2, 1, 0, 1, 2, 3, 3, 5, 4],
    #[3, 3, 2, 1, 1, 0, 1, 2, 2, 5, 4],
    #[4, 4, 3, 2, 2, 1, 0, 1, 1, 6, 5],
    #[5, 5, 4, 3, 3, 2, 1, 0, 1, 7, 6],
    #[5, 5, 4, 3, 3, 2, 1, 1, 0, 7, 6],
    #[2, 3, 3, 4, 5, 5, 6, 7, 7, 0, 1],
    #[1, 2, 2, 3, 4, 4, 5, 6, 6, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 4, 3, 2, 1],
    #[1, 0, 1, 2, 3, 3, 4, 5, 4, 3, 2],
    #[1, 1, 0, 1, 2, 2, 3, 4, 4, 3, 2],
    #[2, 2, 1, 0, 1, 1, 2, 3, 3, 4, 3],
    #[3, 3, 2, 1, 0, 1, 2, 3, 3, 4, 4],
    #[3, 3, 2, 1, 1, 0, 1, 2, 2, 3, 4],
    #[4, 4, 3, 2, 2, 1, 0, 1, 1, 2, 3],
    #[4, 5, 4, 3, 3, 2, 1, 0, 1, 2, 3],
    #[3, 4, 4, 3, 3, 2, 1, 1, 0, 1, 2],
    #[2, 3, 3, 4, 4, 3, 2, 2, 1, 0, 1],
    #[1, 2, 2, 3, 4, 4, 3, 3, 2, 1, 0]],
  #[#[0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7],
    #[1, 0, 1, 2, 3, 3, 4, 5, 5, 6, 7],
    #[1, 1, 0, 1, 2, 2, 3, 4, 4, 5, 6],
    #[2, 2, 1, 0, 1, 1, 2, 3, 3, 4, 5],
    #[3, 3, 2, 1, 0, 1, 2, 3, 3, 4, 5],
    #[3, 3, 2, 1, 1, 0, 1, 2, 2, 3, 4],
    #[4, 4, 3, 2, 2, 1, 0, 1, 1, 2, 3],
    #[5, 5, 4, 3, 3, 2, 1, 0, 1, 2, 3],
    #[5, 5, 4, 3, 3, 2, 1, 1, 0, 1, 2],
    #[6, 6, 5, 4, 4, 3, 2, 2, 1, 0, 1],
    #[7, 7, 6, 5, 5, 4, 3, 3, 2, 1, 0]]]

private theorem mappedDistanceBound {A B : Type*} {J : SimpleGraph A} {K : SimpleGraph B}
    (f : J →g K) (hc : J.Connected) (a b : A) :
    K.dist (f a) (f b) ≤ J.dist a b := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  simpa [hp] using (K.dist_le (p.map f))

private theorem doubledWiener_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (conn : G.Connected) :
    doubledWiener G = doubledWiener H := by
  have same (v w : V) : G.dist v w = H.dist (e v) (e w) := by
    apply le_antisymm
    · simpa using mappedDistanceBound e.symm.toHom (e.connected_iff.mp conn) (e v) (e w)
    · exact mappedDistanceBound e.toHom conn v w
  unfold doubledWiener
  exact Fintype.sum_equiv e.toEquiv _ _ fun v =>
    Fintype.sum_equiv e.toEquiv _ _ fun w => same v w

open scoped Sym2

private def graphEdge (u v : Fin 12) : Prop :=
  (cycleGraph 12).Adj u v ∨ s(u,v) ∈ chordSet ∧ u ≠ v

private instance (u v : Fin 12) : Decidable (graphEdge u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

private theorem recordedEdge (u v : Fin 12) : recordedGraph.Adj u v ↔ graphEdge u v := by
  rw [recordedGraph, sup_adj, fromEdgeSet_adj]
  rfl

private def remaining (gone : Fin 12) (i : Fin 11) : {v : Fin 12 // v ≠ gone} :=
  ⟨gone.succAbove i, Fin.succAbove_ne _ _⟩

private theorem remaining_bijective (gone : Fin 12) : Function.Bijective (remaining gone) := by
  constructor
  · intro i j h
    exact gone.succAbove_right_injective (congrArg Subtype.val h)
  · intro v
    obtain ⟨i, hi⟩ : v.val ∈ Set.range gone.succAbove := by
      simpa using v.property
    exact ⟨i, Subtype.ext hi⟩

private def reindexed (gone : Fin 12) : SimpleGraph (Fin 11) :=
  (erasedGraph gone).comap (remaining gone)

private theorem reindexedEdge (gone : Fin 12) (u v : Fin 11) :
    (reindexed gone).Adj u v ↔ graphEdge (gone.succAbove u) (gone.succAbove v) :=
  recordedEdge _ _

private noncomputable def erasedIso (gone : Fin 12) : reindexed gone ≃g erasedGraph gone where
  toEquiv := Equiv.ofBijective _ (remaining_bijective gone)
  map_rel_iff' := Iff.rfl

private def originalDistance (u v : Fin 12) : ℕ :=
  (originalTable[u.val]?.getD #[])[v.val]?.getD 0

private def erasedDistance (gone : Fin 12) (u v : Fin 11) : ℕ :=
  ((erasedTables[gone.val]?.getD #[])[u.val]?.getD #[])[v.val]?.getD 0

private theorem originalDistances : recordedGraph.Connected ∧
    ∀ u w, recordedGraph.dist u w = originalDistance u w := by
  apply certifiedDistances
  · decide +kernel
  · simp only [recordedEdge]
    decide +kernel
  · simp only [recordedEdge]
    decide +kernel

private theorem erasedDistances (gone : Fin 12) : (reindexed gone).Connected ∧
    ∀ u w, (reindexed gone).dist u w = erasedDistance gone u w := by
  apply certifiedDistances
  · fin_cases gone <;> decide +kernel
  · simp only [reindexedEdge]
    fin_cases gone <;> decide +kernel
  · simp only [reindexedEdge]
    fin_cases gone <;> decide +kernel

private theorem originalWiener :
    doubledWiener recordedGraph = ∑ u, ∑ v, originalDistance u v := by
  simp only [doubledWiener, originalDistances.2]

private theorem erasedWiener (gone : Fin 12) :
    doubledWiener (erasedGraph gone) = ∑ u, ∑ v, erasedDistance gone u v := by
  rw [← doubledWiener_iso (erasedIso gone) (erasedDistances gone).1]
  simp only [doubledWiener, (erasedDistances gone).2]

private def wienerMatches (gone : Fin 12) : Prop :=
  (∑ u, ∑ v, erasedDistance gone u v) = (∑ u, ∑ v, originalDistance u v)

private instance (gone : Fin 12) : Decidable (wienerMatches gone) :=
  inferInstanceAs (Decidable (_ = _ : Prop))

private def matchingVertices : Finset (Fin 12) := Finset.univ.filter wienerMatches

private theorem matchingCard : matchingVertices.card = 8 := by decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨originalDistances.1, ?_⟩
  have setEq : {x : Fin 12 | (erasedGraph x).Connected ∧
      doubledWiener (erasedGraph x) = doubledWiener recordedGraph} =
      (matchingVertices : Set (Fin 12)) := by
    ext gone
    have conn := (erasedIso gone).connected_iff.mp (erasedDistances gone).1
    simp [matchingVertices, wienerMatches, conn, erasedWiener, originalWiener]
  rw [setEq, Set.ncard_coe_finset]
  exact matchingCard
