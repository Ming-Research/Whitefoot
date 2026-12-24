//! Projected reads and their diagnostic call-path provenance.
use super::super::super::model::CheckedSegmentSource;
use super::*;

impl Walker<'_> {
    pub(super) fn read_element(
        &mut self,
        state: &mut State,
        container: ContainerId,
        indices: Vec<Linear>,
        ty: CheckedType,
        carrier: &NodePath,
    ) -> Value {
        self.read_projection(
            state,
            container,
            indices,
            Some(Vec::new()),
            ty,
            carrier,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn read_projection(
        &mut self,
        state: &mut State,
        container: ContainerId,
        indices: Vec<Linear>,
        projection: Option<Vec<CheckedRangeProjection>>,
        ty: CheckedType,
        carrier: &NodePath,
        barrier: Option<&RangeBarrier>,
    ) -> Value {
        self.access(container, &indices, false, carrier, state);
        match (ty, projection) {
            (CheckedType::Integer(integer), Some(projection)) => {
                let version = state.version(&mut self.world, container);
                let value = self.world.read(version, indices, projection, Some(integer));
                self.record_read_provenance(&value, barrier);
                Value::Int(value)
            }
            (CheckedType::Bool, Some(mut projection)) => {
                let version = state.version(&mut self.world, container);
                projection.push(CheckedRangeProjection::Tag(2));
                let tag = self
                    .world
                    .read(version, indices, projection, Some(IntegerType::U64));
                self.record_read_provenance(&tag, barrier);
                Value::Bool(Cond::Unknown, tag)
            }
            (other, Some(projection))
                if !matches!(
                    other,
                    CheckedType::Bool | CheckedType::Unit | CheckedType::Float(_)
                ) =>
            {
                let version = state.version(&mut self.world, container);
                let location = Location::root(Origin::Constructed(self.world.new_origin()));
                state.set_slot(
                    &mut self.world,
                    location.clone(),
                    Slot::Read(ReadSource {
                        version,
                        indices,
                        projection,
                    }),
                );
                Value::Owned(location)
            }
            (other, _) => self.opaque_of(other),
        }
    }

    /// The run a segment, `all` or page selection names. `reads_length` says
    /// whether evaluating it reads the length, which is recorded as an access
    /// of the base it lies below [RANGE-5, REF-4].
    pub(super) fn segment_view(
        &mut self,
        state: &mut State,
        carrier: &NodePath,
        root: &CheckedSegmentSource,
        segment: &CheckedSegmentSelect,
        reads_length: bool,
    ) -> View {
        let (target, barrier) = match root {
            CheckedSegmentSource::Storage(root) => {
                let barrier = Self::root_barrier(state, root.root);
                let target = self.path_target(state, root.root, &root.path);
                if reads_length {
                    self.length_access(state, &target, root.root, carrier);
                }
                (target, barrier)
            }
            CheckedSegmentSource::Element(place) => {
                let view = self.range_element_view(state, place);
                if reads_length {
                    self.unplaced_view(&view, false, carrier, state);
                }
                let target = match &view {
                    View::Element { .. } => effects::effect_target(&view),
                    _ => Target::Unknown,
                };
                let barrier = match view {
                    View::Element { barrier, .. } => barrier,
                    _ => None,
                };
                (target, barrier)
            }
        };
        let (CheckedSegmentSelect::One(index) | CheckedSegmentSelect::Page(index)) = segment else {
            return View::Unknown;
        };
        let row = self.int(state, &index.offset);
        let page = matches!(segment, CheckedSegmentSelect::Page(_));
        let length = self.target_measure(
            state,
            &target,
            root.ty(),
            if page {
                CheckedMeasure::Pages
            } else {
                CheckedMeasure::Length
            },
        );
        self.ordinary_bound(state, &index.obligation, &row, length);
        if page {
            // OWN-7 deliberately supplies no page/logical-index
            // arithmetic. Retain the page's logical write footprint
            // without pretending that page-local reads have an index.
            return self.unindexed_view(state, target, barrier);
        }
        match target {
            Target::Location(location) => {
                let location = state.resolve(&location);
                match state.container(&mut self.world, location, 2) {
                    Some(container) => {
                        let generation = state.generation(container);
                        let length = self
                            .world
                            .segment_length(container, generation, row.clone());
                        View::Run {
                            container,
                            prefix: vec![row],
                            offset: Linear::constant(0),
                            length,
                            barrier: None,
                            projection: Vec::new(),
                        }
                    }
                    None => View::Unknown,
                }
            }
            Target::Element {
                container,
                mut indices,
                projection: Some(mut projection),
            } => {
                projection.push(CheckedRangeProjection::Index(indices.len() as u32));
                indices.push(row);
                let mut length_path = projection.clone();
                length_path.push(CheckedRangeProjection::Measure(CheckedMeasure::Length));
                let version = state.version(&mut self.world, container);
                let length = self.world.read(
                    version,
                    indices.clone(),
                    length_path,
                    Some(IntegerType::U64),
                );
                projection.push(CheckedRangeProjection::Index(indices.len() as u32));
                View::Run {
                    container,
                    prefix: indices,
                    offset: Linear::constant(0),
                    length,
                    barrier,
                    projection,
                }
            }
            _ => View::Unknown,
        }
    }
}
