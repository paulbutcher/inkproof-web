# Changelog

## [0.39.1]

- Upgrades to inkproof-gpu 0.32.0 and inkproof-scene 0.37.0, which draw a scaled packed envelope from its packed columns instead of rationals, much faster at a devicePixelRatio above 1.

## [0.39.0]

- Converts floats to natural numbers with inkproof-float 0.10.0's `Float.toNat`, so `SeriesEvent.decode_eq` now states its result through it.

## [0.38.6]

- Upgrades to inkproof-scene 0.36.0, which keeps a packed envelope packed when scaled.

## [0.38.5]

- Upgrades to inkproof-gpu 0.31.0, which takes a packed envelope column's words from the floats without rationals, much cheaper under Lasm.

## [0.38.4]

- Upgrades to inkproof-gpu 0.30.0, which tessellates a packed envelope into its words directly, with the same words and much less work per column.

## [0.38.3]

- Draws `Shape.packedEnvelope` (inkproof-scene 0.35.0) in a chart's scene, on inkproof-gpu 0.29.0.

## [0.38.2]

- `Scene.segments` gives a frame as parts, which the host copies into one JavaScript buffer after `Scene.commands`, so a frame too large to join in the WebAssembly heap can be drawn.
- The tests that need a real GPU run alone under `GUILD_GPU=1`, and `test/gpu-paths` lists what they depend on.

## [0.38.1]

- `registerRetainedRedrawable` and `registerFocusedRedrawable` return a `Redraw` that makes a chart again from the page's changed data, forgetting its buffers and keeping its hidden series.

## [0.38.0]

- `Access.zoomable := false` marks a chart whose view is only for the cursor, tooltip and legend: it takes no wheel, drag or touch input, so the page scrolls over it.

## [0.37.0]

- A `Trace` has a `suffix` and `decimals` for its y values in the legend and tooltip, such as `" %"` and 2 for `CPU: 12.50 %`; `showSeries` writes them.
- `Access.yScale` puts a chart on a log, symlog or supplied y scale, with the cursor, tooltip, zoom and selection following it and reporting data values.

## [0.36.0]

- A `button[data-lock]` switches a chart's `lock` attribute between `shared` and `local`, with the `buttons` option of `Host.register`; `Lock.toggled` is the rule.

## [0.35.0]

- A press on a `select-x` or `select-xy` chart whose selection covers the whole range, as a chart in a group shows before anything is selected, draws a new selection instead of grabbing it.

## [0.34.0]

- The `by-label` word of the `focus` attribute shares the focused series with the charts of the group by its name, whatever their series order.
- The `lock` attribute (`shared` or `local`) makes a click hold the cursor until the next click, on the whole group or on the chart clicked alone; without it nothing changes.

## [0.33.0]

- The `select-xy` word of the `interaction` attribute selects a rectangle, with a grip at each edge; the `inkproof-select` event gains `yStart` and `yEnd`, and the other charts of the group show both ranges.

## [0.32.0]

- Box zoom takes a `box-auto-uni-Npx` form: a box smaller than N pixels on both sides zooms both axes, a larger one only its longer side (`BoxConfig.uni`, `BoxConfig.axesFor`).
- The `focus` attribute (`Focus.parse`) finds the series nearest the pointer, dispatches `inkproof-focus` and dims the other series' legend entries.
- `registerFocusedAs` redraws with each series' opacity (`Focus.alphas`).
- A band of a `select-x` chart shows a grip at each edge; dragging a grip resizes the band and dragging inside it moves it.

## [0.31.0]

- The `dblclick-reset` word of the `interaction` attribute makes a double click on the plot restore the home view (`Interaction.dblclickReset`).

## [0.30.0]

- `registerRetainedAs` decodes the `inkproof-series` event and keeps each chart's hidden series (`SeriesEvent`, `Hidden.apply`), so a page writes no listener.
- `Pixels`, `registerCanvas`, `registerCanvasTitled` and `Retention` give a loader the canvas's sizes and theme as one value and keep a chart's GPU buffers across redraws.

## [0.29.0]

- A `Trace` can name the map from its own y values to the first y axis's coordinates (`toLeft`), so a series on a second y axis is found and marked where it is drawn and the tooltip gives its own y.

## [0.28.1]

- The `axis-title-left`, `-right`, `-top` and `-bottom` attributes give an axis's title text to a loader registered with `registerTitled`, which places it with `axisTitleMeasured`.

## [0.28.0]

- A `Trace` can carry a size and a label for each point (`sizes`, `labels`), so the tooltip names the nearest bubble's label and values; the application draws the bubbles with Scene.

## [0.27.1]

- `axisTitle` and `axisTitleMeasured` place an axis title `axisTitleGap` (8 pixels) beyond the widest tick label, turned on a left or right axis, with the margin the plot must reserve for it.

## [0.27.0]

- The `highlight` attribute fills the item under the pointer and shows its description as a tooltip; the application gives the items in `Access.items`.

## [0.26.0]

- The `theme` attribute (`light`, `dark` or `auto`) fills the plot with the theme's background and sets the legend, tooltip and title colours; `registerThemed` gives the loader the theme for `Theme.applyAxis`.
- Requires Scene 0.32.0.

## [0.25.2]

- The `chart-title` attribute draws a centred title above the plot, which shrinks by its height.
## [0.25.1]

- `Host.Label` has an optional `second` line, painted under the first, and `Label.ofPlaced` fills it from the context of a time-axis label.
- Requires Scene 0.30.0 and Axis 0.14.0.

## [0.25.0]

- `SceneCache.buildRetained` gives the frame builder Gpu's `Retained` and whether nothing has yet been drawn, and keeps the `Retained` it returns across frames; a lost context empties it.
- Requires Gpu 0.22.0.

## [0.24.1]

- The README's `require` example names no version.

## [0.24.0]

- `showFloat` is written through Core's `Decimal.trimZeros`, and `showFloat_eq` is proved from it.

## [0.23.0]

- The `number-format` attribute is a list of words (`en`, `de`, `fr`, `compact`, and decimals such as `2dp`) that sets how the legend, its readout and the tooltip write numbers; `Legend.text`, `Legend.readout`, `Legend.tooltip`, `Tooltip.single` and `Tooltip.sharedText` take the format, and `showNumber` writes one number.
- Axis labels are set in the font and colour of their `TextStyle` (10px sans-serif unless the scene says otherwise), and the legend's look comes from `--inkproof-legend-color`, `--inkproof-legend-font-family` and `--inkproof-legend-font-size`.
- Requires Scene 0.28.0, Axis 0.13.0 and Gpu 0.20.0.

## [0.22.0]

- The `cursor` attribute is a list of words: lines (`x`, `y`, `xy`), `dotted`, markers on each series (`markers`, `nearest-marker`), their fill (`filled`, `outline`) and size (`6px`); `CursorStyle.parse` replaces `CursorMode.parse`, `MarkerMode.parse` and `MarkerStyle.parse`.
- The `interaction` attribute is a list of words: `wheel-zoom`, `wheel-ctrl`, `no-wheel`, `touch`, `no-touch`, `drag-pan`, `drag-box`, `no-drag`, `box-x`, `box-y`, `box-xy`, `box-auto`, `select-x` and the least box drag (`4px`); `Interaction.parse` replaces `BoxConfig.parse`, `DragMode.parse`, `WheelMode.parse`, `TouchMode.parse` and `SelectMode.parse`.
- The attributes `cursor-dotted`, `markers`, `marker-size`, `marker-fill`, `wheel`, `touch`, `drag`, `box-zoom`, `box-min` and `select` are removed; two words for one choice, or an unknown word, is reported as `inkproof-error`.

## [0.21.0]

- The `wheel` (`zoom`, `ctrl`, `off`), `touch` (`on`, `off`) and `drag` (`off`) attributes turn each input on or off.
- A chart passes unused wheel, touch and drag input to the browser.
- A chart with no view or a range selector no longer blocks touch scrolling.
- `WheelMode` and `TouchMode` are the pure parts of the new attributes.
- The `markers` attribute (`off`, `all`, `nearest`) draws a marker on each series at the cursor.
- `marker-size` sizes the markers and `marker-fill` fills or outlines them.
- `Trace.hollow` marks a series whose markers are hollow, which the cursor marker fills.

## [0.20.0]

- The `legend` attribute is a list of words: placement, layout (row or column), `static`, and which cursor readouts show (`x`, `y`, `no-x`, `no-y`); existing values are unchanged.
- The `tooltip` attribute is a list of words: its anchor (`point` or `pointer`), the corner it opens from and its offset, `shared` for every series at the cursor's x and `no-x-value`; it stays inside the chart, and a page styles it with `--inkproof-tooltip-*` custom properties or `::part(tooltip)`; existing values are unchanged.

## [0.19.1]

- `Nearest.argmin` is defined by Lean core's `List.minOn?`, with its signature unchanged.

## [0.19.0]

- A group can give text in place of numbers (`ValueGroup.words`), such as a state at the cursor's x, shown in the legend with a dash where there is none.

## [0.18.0]

- `Access.groups` lists groups of named values per x, such as a candle's open, high, low and close; the legend shows them at the x nearest the cursor, or the last x with no cursor, and a group marked hideable toggles on a click and is reported as `inkproof-group`.

## [0.17.0]

- `Host.registerPixels` gives the loader the CSS and the backing store sizes, so a frame's clips and stroke widths can match the canvas at any device pixel ratio.
- `legend="static"` (or `static bottom`) lists each series' colour and name with no values or readout, and still hides or shows a series on a click; `Legend.parseStyle` replaces `Legend.parsePlacement`.
- A legend row whose value is missing reads as a dash, never NaN or a neighbouring point's value.
- The tooltip no longer overflows the stack over a trace of half a million points.

## [0.16.0]

- `legend="bottom"` puts the legend below the plot, outside it.
- `Host.registerSized` gives the loader the chart's CSS size and calls it again once the size settles after a resize.

## [0.15.1]

- The generated interpreter comes from Gpu v0.13.0, so a gradient fill or stroke is drawn blended between its stops.

## [0.15.0]

- A legend row shows its series' last value, marked "(last)", when the cursor is away.
- The legend starts with a readout of the cursor's position.
- The `cursor-dotted` attribute draws the cursor lines dotted.

## [0.14.1]

- A pointer press on a legend entry no longer reaches the chart's pointer capture, so a real click hides or shows its series.

## [0.14.0]

- The `tooltip` attribute shows the series and values of the visible point nearest the pointer, and the `legend` attribute lists the series with their value at the cursor's x and a click to hide or show each, reported as `inkproof-series`; `Nearest.find` (proved least), `Legend.rows`, `Legend.toggle`, `Trace` and `Access.traces` are the pure parts.

## [0.13.0]

- `SceneState` and `SceneCache` keep a chart's GPU cache across frames, discard it when the context is lost, number buffers per chart, and let a page invalidate it when its data changes.
- The `buttons` option of `Host.register` wires `data-reset` and `data-unlink` buttons with no page script; `Host.viewOf` and `Host.pointerOf` decode the `inkproof-view` and `inkproof-pointer` details.

## [0.12.0]

- The `cursor` attribute draws lines at the data position under the pointer, shown on the other charts of the group too; `CursorMode` and `Cursor.lines` are the pure parts.
- The `select` attribute makes a drag on a chart draw, move or resize a band over its x range, reported as `inkproof-select` and set with `Host.setSelection`; the group's other charts show the band as their x range; `SelectMode` and `Select` are the pure parts, on Viewport v0.10.0's `Selection`.

## [0.11.0]

- The `group` attribute links chart elements: those with the same name follow one another's x range from pointer and key input, and one that drops or changes the attribute stops following.

## [0.10.0]

- The `drag` attribute (`pan` by default, or `box`) makes a plain drag draw the box zoom and shift-drag pan; `DragMode` is the pure choice.

## [0.9.1]

- Requires Gpu v0.10.0 and regenerates `gpu-js` from it, so pixel-size strokes and markers draw.

## [0.9.0]

- The `box-zoom` and `box-min` attributes choose which axes a shift-drag box zooms and the least drag that counts; `BoxConfig` is the pure choice, over Viewport's `Gesture.boxOver` (v0.7.0).

## [0.8.0]

- `Access.plotOrigin` says where the plot lies in the element; pointer positions are taken from it, and a pointer outside the plot starts no gesture and reports no position.

## [0.7.0]

- `Host.setScene` replaces a chart's scene keeping its `Nav`, and `Host.apply` applies a `Command` to a chart, with `Nav.clamp` keeping the cursor inside the new data.

## [0.6.2]

- `Label.ofPlaced` and `Label.ofDrawing` turn Scene's placed axis labels into `Host.Label`s; Web requires Scene v0.11.0 and Axis v0.6.0.

## [0.6.1]

- A `Host.Label` has an alignment, a baseline and a rotation, drawn by the Canvas 2D layer.

## [0.6.0]

- The pointer gesture conversions come from Viewport's `Gesture`; `Pointer` and `Px` are removed from Web.

## [0.5.0]

- The chart zooms, pans and box-zooms from a wheel, drag or pinch, and reports the data position under the pointer as `inkproof-pointer`.
- When the last chart is removed the host deletes the buffers and programs it still holds.

## [0.4.9]

- The host keeps interpreter state between draws, so command lists may draw buffers uploaded earlier, and reports context restoration.

## [0.4.8]

- Tile queries read the clock once every 32 steps instead of three boundary crossings on every step.

## [0.4.7]

- Tile queries yield to the event loop after 8 ms of work instead of after every tile.

## [0.4.6]

- `Host.TileCache` is now `TileCache M`, keeps decoded tiles, and lets queries running at once share one fetch per tile.

## [0.4.5]

- Adds `Host.TileCache`, a bounded least-recently-used cache of fetched tiles that `queryTiles`, `queryColumns` and `queryColumnsFrom` take as an optional argument.

## [0.4.4]

- Adds `Host.queryColumnsFrom`, per-column aggregates over a pyramid stored from level `k0`, with the leaves read from raw files by byte range.

## [0.4.3]

- Adds `Host.queryColumns`, per-column aggregates over a tiled pyramid; requires Core v0.11.0.

## [0.4.2]

- Adds `Host.fetchTile`, fetching a tile with an optional byte range; `queryTiles` uses it.

## [0.4.1]

- Interprets Gpu v0.5.0's scissor command; requires Gpu v0.5.0.

## [0.4.0]

- Keyboard control (zoom, pan, cursor, series) and accessible summaries and data tables on the chart element.

## [0.3.0]

- Tile queries use Core's `Aggregate.foldTilesM`; Web's own copy is removed.

## [0.2.0]

- Tile queries that fetch and aggregate with Core's aggregation, one tile at a time without blocking the main thread.

## [0.1.0]

- A custom element that hosts Gpu's generated interpreter on one shared WebGL2 context with a Canvas 2D text layer, follows resizes, device pixel ratio changes and context loss, and reports invalid attributes.
- Browser text measurements for Axis, cached by font and text.
