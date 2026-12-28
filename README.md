# Pixel Studio — Sprite Editor & Animation Maker

This is the multi-file web project version of the supplied TSX application.

## Requirements
- Node.js 20.19+ or 22.12+
- npm

## Run locally
1. Extract this ZIP.
2. Open the extracted `pixel-studio-web` folder in VS Code.
3. Open Terminal > New Terminal.
4. Run `npm install`.
5. Run `npm run dev`.
6. Open the local URL printed by Vite (usually http://localhost:5173).

## Create a production build
Run `npm run build`. The deployable site will be generated in the `dist/` folder. Upload the contents of `dist/` to a static hosting provider, or serve that folder from a web server.

## Notes
- This project keeps the original application code in `src/App.tsx` and adds the React/Vite entry point and Tailwind CSS setup.
- It processes sprite files in the browser. Project data uses browser IndexedDB, so projects are stored per browser profile/device; export project backups regularly.
- Use the app through the Vite development server or a web server for the best compatibility with browser storage and file APIs. Do not open the source `index.html` directly from the file system.


## Deploy to GitHub Pages

This repository is configured for the project URL:
`https://evera-lab.github.io/Eve-Sprite-Runner/`

1. Commit and push the contents of this project to the repository's `main` branch.
2. In GitHub, open **Settings → Pages**.
3. Under **Build and deployment → Source**, select **GitHub Actions**.
4. Open the **Actions** tab and wait for **Deploy to GitHub Pages** to finish successfully.
5. Open the project URL above.

The workflow builds the Vite application and publishes the generated `dist/` folder.
Do not configure Pages to publish the repository root or the `src/` folder.
