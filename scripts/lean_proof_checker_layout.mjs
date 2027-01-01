// Lay out the graphs of lean/proof_checker/benchmarks.json (written by lean/python/lean_proof_checker_benchmarks.py)
// with msagljs and store the node centers and edge paths in the file, so that rendering
// lean-proof-checker.html needs Python only. In an empty directory:
//
//   npm install --ignore-scripts @msagl/core@1.1.28 esbuild
//   NODE_PATH=node_modules npx esbuild Z3/scripts/lean_proof_checker_layout.mjs --bundle --platform=node --outfile=layout.cjs
//   node layout.cjs Z3/lean/proof_checker/benchmarks.json
//
// The layout is multidimensional scaling: the larger the share of a family's verified proofs that
// use a rule, the shorter their edge. The edges are splines routed around the other nodes.
import * as msagl from '@msagl/core'
import {MdsGraphLayout} from '@msagl/core/dist/layout/mds/mDSGraphLayout.js'
import fs from 'fs'

const file = process.argv[2]
const data = JSON.parse(fs.readFileSync(file, 'utf8'))
const FAMILY = [86, 46]
const label = (rule) => (data.labels[rule] || [rule.replace(/^log /, '')])[0] // as in lean_proof_checker_graph.js
const ruleSize = (rule) => [label(rule).length * 7.8 + 16, 24]

function layout(families) {
  const linked = Object.entries(families).filter(([, family]) => family.verified)
  const rules = [...new Set(linked.flatMap(([, family]) => Object.keys(family.rules)))].sort()
  const graph = new msagl.Graph()
  const geometry = new msagl.GeomGraph(graph)
  for (const [name, [width, height]] of [...linked.map(([name]) => [name, FAMILY]), ...rules.map((r) => [r, ruleSize(r)])]) {
    const node = new msagl.GeomNode(graph.addNode(new msagl.Node(name)))
    node.boundaryCurve = msagl.CurveFactory.mkRectangleWithRoundedCorners(width, height, 5, 5, new msagl.Point(0, 0))
  }
  const share = new Map()
  for (const [name, family] of linked)
    for (const [rule, proofs] of Object.entries(family.rules))
      share.set(new msagl.GeomEdge(new msagl.Edge(graph.findNode(name), graph.findNode(rule))), proofs / family.verified)

  const settings = new msagl.MdsLayoutSettings()
  Object.assign(settings, {ScaleX: 190, ScaleY: 125, IterationsWithMajorization: 100, NodeSeparation: 14})
  geometry.layoutSettings = settings
  new MdsGraphLayout(settings, geometry, new msagl.CancelToken(), (edge) => 2.5 - 1.5 * share.get(edge)).run()
  const routing = settings.commonSettings.edgeRoutingSettings
  routing.EdgeRoutingMode = msagl.EdgeRoutingMode.Spline
  routing.Padding = 3
  msagl.routeEdges(geometry, [...share.keys()], new msagl.CancelToken())

  // SVG's y axis points down.
  const point = (p) => [+p.x.toFixed(1), +(-p.y).toFixed(1)]
  const nodes = {}
  for (const node of graph.shallowNodes) nodes[node.id] = point(msagl.GeomNode.getGeom(node).center)
  const edges = [...share.keys()].map((edge) => {
    if (!edge.curve) throw new Error(`no route from ${edge.source.id} to ${edge.target.id}`)
    const path = msagl.interpolateICurve(edge.curve, 0.3).map((p) => point(p).join(' '))
    return [edge.source.id, edge.target.id, 'M' + path.join('L')]
  })
  return {nodes, edges}
}

for (const format of data.formats) format.layout = layout(format.families)
fs.writeFileSync(file, JSON.stringify(data, null, 1) + '\n')
